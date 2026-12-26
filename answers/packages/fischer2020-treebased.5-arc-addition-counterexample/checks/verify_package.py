#!/usr/bin/env python3
"""Static source/package checks. This script does not run or simulate Lean."""
from pathlib import Path
import json
import hashlib
import zipfile
import re
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
lean = root / "lean"
subprocess.run([sys.executable, str(lean / "scripts/sync_challenge_defs.py"), "--check"], check=True)
challenge = (lean / "palomar/RootedArcAddition/Challenge.lean").read_text()
solution = (lean / "palomar/RootedArcAddition/Solution.lean").read_text()
pattern = r"^theorem\s+(\w+)\b([\s\S]*?)\s*:=\s*by"
def statements(text):
    return {name: re.sub(r"\s+", " ", body).strip()
            for name, body in re.findall(pattern, text, re.MULTILINE)}
assert statements(challenge) == statements(solution), "Challenge/Solution statement mismatch"
assert len(statements(solution)) == 3
config = json.loads((lean / "palomar/RootedArcAddition/comparator.json").read_text())
assert {n.split(".")[-1] for n in config["theorem_names"]} == set(statements(solution))

files = sorted((lean / "RootedArcAddition").glob("*.lean")) + [lean / "palomar/RootedArcAddition/Solution.lean"]
for path in files:
    assert not re.search(r"/--(?:(?!-/).)*-/\s*/--", path.read_text(), re.DOTALL), path
    text = re.sub(r"/\-[\s\S]*?\-/", "", path.read_text())
    text = re.sub(r"--[^\n]*", "", text)
    assert not re.search(r"\b(sorry|admit|native_decide)\b", text), path
    assert not re.search(r"^\s*axiom\b", text, re.MULTILINE), path
    for module in re.findall(r"^import (RootedArcAddition\.\w+)", text, re.MULTILINE):
        assert (lean / (module.replace(".", "/") + ".lean")).exists(), module

assert len(re.findall(r"\bsorry\b", challenge)) == 3
manifest = json.loads((lean / "lake-manifest.json").read_text())
assert manifest["name"] == "RootedArcAddition"
assert next(x for x in manifest["packages"] if x["name"] == "mathlib")["inputRev"] == "v4.37.0-rc1"
assert (lean / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
for name in ["paper", "extensions"]:
    assert (root / "docs" / (name + ".pdf")).read_bytes().startswith(b"%PDF-")
    assert (root / "docs" / (name + ".tex")).exists()
manifest = json.loads((root / "submission/bundle-manifest.json").read_text())
with zipfile.ZipFile(root / "submission/palomar-source.zip") as archive:
    names = archive.namelist()
    packaged = manifest.keys() | {"submission/bundle-manifest.json"}
    assert len(names) == len(packaged)
    assert set(names) == {root.name + "/" + rel for rel in packaged}
    assert archive.testzip() is None
    for rel, expected in manifest.items():
        content = (root / rel).read_bytes()
        assert len(content) == expected["bytes"], rel
        assert hashlib.sha256(content).hexdigest() == expected["sha256"], rel
        assert archive.read(root.name + "/" + rel) == content, rel
    assert archive.read(root.name + "/submission/bundle-manifest.json") == (root / "submission/bundle-manifest.json").read_bytes()
print("PASS: submission ZIP and manifest match all packaged files")
print(f"PASS: 3 identical Challenge/Solution statements; {len(files)} library/Solution files without proof holes or added axioms")
