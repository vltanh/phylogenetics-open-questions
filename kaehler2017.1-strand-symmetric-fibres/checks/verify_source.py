#!/usr/bin/env python3
"""Check package/source integrity; does not run Lean or infer kernel success."""
from pathlib import Path
import importlib.util
import json
import re

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
spec = importlib.util.spec_from_file_location("sync_targets", LEAN / "scripts" / "sync_targets.py")
sync = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sync)

for filename, expected in sync.generated().items():
    actual = (LEAN / "palomar" / "StrandFibres" / filename).read_text()
    assert actual == expected, f"source signature drift in {filename}"

files = list((LEAN / "StrandFibres").glob("*.lean")) + [LEAN / "palomar" / "StrandFibres" / "Solution.lean"]
for path in files:
    text = path.read_text()
    assert not re.search(r"\b(sorry|admit|sorryAx)\b", text), path
    assert not re.search(r"^\s*(axiom|opaque)\s", text, re.M), path

defs = (LEAN / "StrandFibres" / "Defs.lean").read_text()
assert not re.search(r"^\s*(theorem|lemma|axiom|opaque)\s", defs, re.M)
challenge = (LEAN / "palomar" / "StrandFibres" / "Challenge.lean").read_text()
imports = re.findall(r"^import\s+(.+)$", challenge, re.M)
assert imports == ["StrandFibres.Defs"]
assert len(re.findall(r"^\s*sorry\s*$", challenge, re.M)) == len(sync.TARGETS)
manifest = json.loads((LEAN / "lake-manifest.json").read_text())
assert manifest["name"] == "StrandFibres"
assert next(x["rev"] for x in manifest["packages"] if x["name"] == "mathlib") == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
print(json.dumps({"source_targets": len(sync.TARGETS), "proof_placeholders": 0,
                  "custom_axiom_declarations": 0, "definition_module": "theorem-free",
                  "lean_compilation": "not run", "kernel_comparison": "not run"}))
