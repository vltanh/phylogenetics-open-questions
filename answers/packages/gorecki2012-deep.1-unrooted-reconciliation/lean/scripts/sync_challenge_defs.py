#!/usr/bin/env python3
"""Check the canonical, theorem-free contract shared by Challenge and Solution.

Definitions are imported from the same modules, so no second elaboration can
silently change a typeclass instance. This is deliberately a check, not a copier.
"""
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parents[1]
allowed = {"UnrootedMDC.Defs", "UnrootedMDC.SegmentDefs"}
challenge = root / "palomar/UnrootedMDC/Challenge.lean"
imports = re.findall(r"^(?:public )?import (\S+)$", challenge.read_text(), re.M)
assert set(imports) == allowed, "Challenge must import precisely the canonical definition modules"
for name in allowed:
    text = (root / (name.replace(".", "/") + ".lean")).read_text()
    assert not re.search(r"^\s*(?:theorem|lemma|axiom|opaque)\s", text, re.M), name
    for dep in re.findall(r"^(?:public )?import (\S+)$", text, re.M):
        assert not dep.startswith("UnrootedMDC.") or dep in allowed, (name, dep)
assert set(sys.argv[1:]) <= {"--check"}, "Only --check is accepted"
print("Canonical Challenge definitions and proof-independent import closure verified")
