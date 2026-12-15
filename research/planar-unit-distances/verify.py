"""Reconstruct the checked source tree and compile it in dependency order."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
PINS = {
    "N": "b43f0c5bfd7a3276597c6a47ad99b9e5b8d3d21f",
    "P": "ebe024885fc9738ee557f8dbb6fa5f9f7f8aab85",
}
LEAN = "11acb17ec6b07a8f9e9173e6845197929540936b"
MATHLIB = "065356127b1dc0016f66b7283ce0ce2c4055aa55"
SOURCE = "6791cd47566362e7b43555b53458ed61f33f57146817373f910eeeb871dff880"
TARGETS = {"UnitDistanceAll": "all_size_unit_distance_651_625",
           "AuditUnitDistance": "unit_distance_growth_all_sizes"}


def check(ok, detail):
    if not ok:
        raise ValueError(detail)


def checkout(git, directory, revision):
    def query(*args):
        return subprocess.check_output([git, "-C", directory, *args], encoding="utf-8",
                                       timeout=90, env=dict(os.environ, GIT_TERMINAL_PROMPT="0",
                                                            GCM_INTERACTIVE="never"))

    check(query("rev-parse", "HEAD").strip() == revision, directory)
    paths = query("ls-files", "-z").split("\0")
    files = set(paths)
    check(len(paths) == len(files), "Unmerged index")

    def read(rel):
        path = (directory / rel).resolve()
        check(rel in files and path.is_relative_to(directory) and path.is_file(), rel)
        return path.read_bytes().replace(b"\r\n", b"\n")

    return read


def generate(sources, work):
    version = "lean/UnitDistance/Sqrt241/V2/"
    names = ["Levels", "Types", "Freedom", "Cap41Prime", "Window41", "Tower",
             "Signature", "Outer"]
    local = work / "inputs"
    local.mkdir()
    generated = work / "derived"
    license_path = local / "LICENSE"
    license_path.write_bytes(sources["N"]("lean/LICENSE"))
    files = []
    for stem in names:
        path = local / (stem + ".lean")
        path.write_bytes(sources["N"](version + path.name))
        files.append(path)
    for tool, args in [("ExactTower.py", [generated, license_path, *files[:6]]),
                       ("WindowProvider.py", [generated, *files[6:]])]:
        subprocess.run([sys.executable, "-X", "utf8", ROOT / tool, *args],
                       check=True, timeout=60)
    return generated


def assemble(sources, work):
    src = work / "src"
    src.mkdir()
    generated = generate(sources, work)
    plan = []
    ledger = hashlib.sha256()
    lines = (ROOT / "modules.txt").read_text(encoding="ascii").splitlines()
    for line in lines:
        tag, name = line.split()
        check(re.fullmatch(r"[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*", name), name)
        rel = name.replace(".", "/") + ".lean"
        if tag == "N":
            data = sources[tag]("lean/" + rel)
        elif tag == "P":
            data = sources[tag](rel)
        else:
            parent = {"D": generated, "L": ROOT}[tag]
            data = (parent / rel).read_bytes().replace(b"\r\n", b"\n")
        ledger.update((line + " " + hashlib.sha256(data).hexdigest() + "\n").encode())
        path = src / rel
        path.parent.mkdir(exist_ok=True, parents=True)
        with path.open("xb") as f:
            f.write(data)
        plan.append(name)
    check(ledger.hexdigest() == SOURCE, "Source digest mismatch")
    print(len(plan), "modules verified", SOURCE, flush=True)
    return src, plan


def build(cfg, sources, src, plan):
    lean = cfg.lean.resolve(strict=True)
    check(cfg.lean.is_absolute() and lean.is_file(), lean)
    packages = cfg.packages.resolve(strict=True)
    version = subprocess.check_output([lean, "--version"], encoding="utf-8", timeout=30)
    check(LEAN[:12] in version and "4.35.0-rc2" in version, version)
    deps = json.loads(sources["P"]("lake-manifest.json"))["packages"]
    check(next(x["rev"] for x in deps if x["name"] == "mathlib") == MATHLIB, "Mathlib pin")
    libs = []
    for dep in deps:
        if dep["name"] == "Cli":
            continue
        pkg = packages / dep["name"]
        checkout(cfg.git, pkg, dep["rev"])
        lib = pkg / ".lake/build/lib/lean"
        check(lib.is_dir(), lib)
        libs.append(lib)
    out = cfg.work / "obj"
    logs = cfg.work / "logs"
    out.mkdir()
    logs.mkdir()
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_SRC_PATH=str(src),
               LEAN_PATH=os.pathsep.join(map(str, [out] + libs)))
    env.pop("LEAN_SYSROOT", None)
    env["PATH"] = str(lean.parent) + os.pathsep + env.get("PATH", "")
    for i, name in enumerate(plan, 1):
        print(i, name, flush=True)
        stem = name.replace(".", "/")
        obj = out / (stem + ".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        log = logs / (name + ".txt")
        cmd = [lean, "-j1", "--root=" + str(src), "-o", obj, src / (stem + ".lean")]
        with log.open("wb") as stream:
            status = subprocess.run(cmd, cwd=src, env=env, stdout=stream, stderr=subprocess.STDOUT)
        check(status.returncode == 0, log)
        with obj.open("rb") as stream:
            check(LEAN.encode() in stream.read(90), obj)
        if name in TARGETS:
            prefix = "'OddLayers." + TARGETS[name] + "' depends on axioms: "
            report = log.read_text(encoding="utf-8")
            line = next((x for x in report.splitlines() if x.startswith(prefix)), "")
            check(line and set(line[len(prefix):].strip("[]").split(", ")) ==
                  {"propext", "Classical.choice", "Quot.sound"}, log)
            print(line)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("git", "naslund", "planar", "work"):
        parser.add_argument("--" + key, type=Path, required=True)
    parser.add_argument("--prepare-only", action="store_true")
    parser.add_argument("--packages", type=Path)
    parser.add_argument("--lean", type=Path)
    cfg = parser.parse_args()
    check(sys.flags.utf8_mode and __debug__, "Run Python with -X utf8 and assertions enabled")
    check(cfg.git.is_absolute() and cfg.git.is_file(), "Use an absolute path for Git")
    if not cfg.prepare_only and not (cfg.lean and cfg.packages):
        parser.error("Supply --lean and --packages or use --prepare-only")
    sources = {"N": checkout(cfg.git, cfg.naslund.resolve(strict=True), PINS["N"]),
               "P": checkout(cfg.git, cfg.planar.resolve(strict=True), PINS["P"])}
    cfg.work = cfg.work.resolve()
    cfg.work.mkdir(parents=True, exist_ok=False)
    src, plan = assemble(sources, cfg.work)
    if not cfg.prepare_only:
        build(cfg, sources, src, plan)


if __name__ == "__main__":
    main()
