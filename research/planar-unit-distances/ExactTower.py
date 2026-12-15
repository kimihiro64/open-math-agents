"""Specialize six Apache-2.0 tower sources at an exact sequence of indices.

Upstream enaslund/unit-distance-bound-0.0427, revision
b43f0c5bfd7a3276597c6a47ad99b9e5b8d3d21f. Pass an unused output directory,
the upstream license, then the six verified sources in dependency order.
Read-only with respect to every original. The ambient project imports the
result as a separate dependency. Its original Unicode source is preserved.
"""
from pathlib import Path
import hashlib
import json
import re
import sys

PINS = {
    "Levels": "3e1b6d02438af5138ab9e5c8c2308075ad3f7820b3d0c1aeec83fe501b8ab7df",
    "Types": "84d791e85b4568435df1ea75cd2171060e107b9e6fce1c582081b3fc27bd64b3",
    "Freedom": "18a1751c401b5e31019ecd591b7e622d915985c5940a330a9caf851e12b3b2da",
    "Cap41Prime": "0219c4f046ea6db72c154c267ec21bdd1143c65b2396890fbd1d1778869c69a2",
    "Window41": "ac3ecf919ab5a8ca42981a1e783c7ed25b4d2a9674a3ac6a3ab063d54b05e4d7",
    "Tower": "19fde15d94648809bfd6952cb4929705c3f4981504b93aa8f34a76d405352d9b",
}
LICENSE = "b40930bbcf80744c86c46a12bc9da056641d722716c378f5659b9e555ef833e1"
ORIGINAL = "UnitDistance.Sqrt241.V2"
NOTICE = """/-
Adapted from Eric Naslund's UnitDistance.Sqrt241.V2.{name} (Apache-2.0).
Modified to use exact dyadic levels, a separate namespace, and imports
suitable for compilation with the local proof. See LICENSE and sources.json.
-/
"""
REPLACEMENT = """-- Normal subgroups are chosen independently at exact indices.
def chain : Nat -> OpenNormalSubgroup A41.ActualQuotient := OddLayers.cut41_layers

theorem chain_tendsto :
    Tendsto (fun j => Nat.card (HasQuotient.Quotient A41.ActualQuotient
      (chain j).toSubgroup)) atTop atTop :=
  OddLayers.cut41_layer_growth

"""
assert REPLACEMENT.isascii() and "!=" not in REPLACEMENT and "|-" not in REPLACEMENT
HEADER = re.compile(r"^(?:(?:public|meta) )*import ([^\n]+)$", re.M)
def digest(b):
    return hashlib.sha256(b).hexdigest()

def once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(old)
    return text.replace(old, new)

def convert(name, source):
    source = source.replace("\r\n","\n")
    if not source.startswith("module\n"):
        raise ValueError(name)
    original = HEADER.findall(source)
    source = source.removeprefix("module\n")
    def rename(s):
        base = s.removeprefix(ORIGINAL + ".")
        return "Dyadic41" + base if base in PINS else s
    parents = [rename(s) for s in original]
    source = HEADER.sub(lambda m: "import " + rename(m[1]), source)
    source = once(source, "@[expose] public section\nset_option backward.privateInPublic true\n", "")
    for op in ("namespace ", "end "):
        source = once(source, "\n"+op+ORIGINAL+"\n", "\n"+op+ORIGINAL+".Exact\n")
    if name == "Levels":
        i = source.index("/-!\n# Version 2:")
        j = source.index("noncomputable section\n",i)
        source = source[:i] + source[j:]
        i = source.index("/-! ### A chain in the cut quotient")
        j = source.index("/-! ### The level groups", i)
        source = source[:i] + REPLACEMENT + source[j:]
        source = "import ExactIndex41\n" + source
        parents.insert(0, "ExactIndex41")
    if HEADER.findall(source) != parents or any(m in ("Mathlib", "Mathlib.Tactic") for m in parents):
        raise ValueError("unexpected imports")
    if re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide|exists_chain)\b|!=|\|-",source):
        raise ValueError("forbidden token")
    return (NOTICE.format(name=name)+source).encode("utf-8"),parents

def main():
    if len(sys.argv) != 3+len(PINS) or not sys.flags.utf8_mode:
        raise ValueError("expected destination, license, and all six upstream files in UTF-8 mode")
    dest,lic = [Path(a).resolve(strict=False) for a in sys.argv[1:3]]
    license_bytes = lic.read_bytes()
    if dest.exists() or digest(license_bytes) != LICENSE:
        raise ValueError("require a fresh destination and matching license")
    outputs = {}
    records = {}
    for name,pos in zip(PINS,sys.argv[3:],strict=True):
        f = Path(pos).resolve(strict=True)
        raw = f.read_bytes()
        if f.name != name+".lean" or digest(raw) != PINS[name]:
            raise ValueError(f)
        out,parents = convert(name,raw.decode("utf-8"))
        unit = "Dyadic41"+name
        outputs[unit+".lean"] = out
        records[unit] = dict(input_sha256=PINS[name],output_sha256=digest(out),imports=parents)
    dest.mkdir()
    outputs["LICENSE"] = license_bytes
    outputs["sources.json"] = (json.dumps(records,indent=2)+"\n").encode("ascii")
    for leaf,raw in outputs.items():
        with (dest/leaf).open("xb") as handle:
            handle.write(raw)
        if (dest/leaf).read_bytes() != raw:
            raise OSError(leaf)
    print(digest(outputs["sources.json"]))

if __name__ == "__main__":
    main()
