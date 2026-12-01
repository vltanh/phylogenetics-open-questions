#!/usr/bin/env python3
"""Static placeholder audit only; this does not inspect compiled axiom dependencies."""
import re
from pathlib import Path

root = Path(__file__).resolve().parents[1]
checked = list((root / "ConverseDomain").glob("*.lean")) + [root / "palomar/ConverseDomain/Solution.lean"]
bad = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe)\b")
for p in checked:
    src = re.sub(r"/\-.*?\-/", "", p.read_text(), flags=re.S)
    src = re.sub(r"--[^\n]*", "", src)
    assert not bad.search(src), f"forbidden token in {p}"
challenge = (root / "palomar/ConverseDomain/Challenge.lean").read_text()
assert len(re.findall(r"^  sorry$", challenge, re.M)) == 8
print("Library/Solution placeholder scan passed; Challenge has 8 intentional target holes")
