"""Prepare the analytic-independent window lemmas from the pinned 41-cap source.

Pass the generated tower directory, then the original Signature and Outer
source paths. The named crop excludes the entire fixed-witness calculation.
The original files are not modified.
"""
import hashlib
import json
import re
import sys
from pathlib import Path

SIG = "b50e006d3e4573db0a9ff79e2b9cc8aeffb62d66cd77bdcb77e4f51c835da15d"
OUTER = "6e4c3e15801a51b08f4498a8b24448792f4a8dbdd2fe37010a41a1e79738e365"
LICENSE = "b40930bbcf80744c86c46a12bc9da056641d722716c378f5659b9e555ef833e1"
def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def prepare():
    if len(sys.argv) != 4 or not sys.flags.utf8_mode:
        raise ValueError("expected tower directory, Signature, Outer")
    base,sig,outer = (Path(s).resolve(strict=True) for s in sys.argv[1:])
    assert sha((base/"LICENSE").read_bytes()) == LICENSE
    signature,source = sig.read_bytes(),outer.read_bytes()
    assert sha(signature) == SIG and sha(source) == OUTER
    text = source.decode("utf-8")
    head = """/-
Adapted from Eric Naslund's UnitDistance.Sqrt241.V2.Outer, Apache-2.0.
Keep the fixed field, prime pairs and complex-place lemma only. Omit the
fixed numerical certificate and the two original asymptotic applications.
-/
import UnitDistance.Sqrt241.V2.Interface
import Dyadic41Signature
set_option autoImplicit false

"""
    tail = "\nend UnitDistance.Sqrt241.V2\n"
    start = text.index("noncomputable section\n")
    finish = text.index("\nend Windows\n",start)+len("\nend Windows\n")
    lemma = text.index("/-- A square root of `-1` excludes every real place.",finish)
    end = text.index("\nopen UnitDistance.Sqrt241.QuadraticRoot in",lemma)
    assert head.isascii() and tail.isascii()
    code = head + text[start:finish] + "\n" + text[lemma:end] + tail
    assert "theorem windowPrimePairFamily_multiplicity" in code
    assert "theorem TowerData.target" not in code
    entries = {"Dyadic41Signature": (signature,SIG), "Dyadic41Windows": (code.encode("utf-8"),OUTER)}
    manifest = {}
    for n,(raw,original) in entries.items():
        content = raw.decode("utf-8")
        imports = re.findall(r"^(?:(?:public|meta) )*import ([^\n]+)$",content,re.M)
        assert imports and not set(imports).intersection({"Mathlib", "Mathlib.Tactic"})
        assert not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b|!=|\|-",content)
        manifest[n] = dict(input_sha256=original,output_sha256=sha(raw),imports=imports)
    outputs = {n+".lean": pair[0] for n,pair in entries.items()}
    outputs["windows.json"] = (json.dumps(manifest,indent=2)+"\n").encode("ascii")
    if any((base/f).exists() for f in outputs):
        raise ValueError("need a fresh window destination")
    for f,raw in outputs.items():
        with (base/f).open("xb") as out:
            out.write(raw)
        assert sha((base/f).read_bytes()) == sha(raw)
    print(sha(outputs["windows.json"]))

if __name__ == "__main__":
    prepare()
