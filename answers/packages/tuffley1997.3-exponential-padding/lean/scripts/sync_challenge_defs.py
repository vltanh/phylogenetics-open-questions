#!/usr/bin/env python3
"""Check that the Challenge uses the shared definition-only module."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
challenge = (ROOT / "palomar/Padding/Challenge.lean").read_text()
definitions = (ROOT / "Padding/Defs.lean").read_text()
assert re.findall(r"^import (.*)$", challenge, re.MULTILINE) == ["Padding.Defs"]
assert re.findall(r"^import (.*)$", definitions, re.MULTILINE) == ["Mathlib"]
assert not re.search(r"^(theorem|lemma)\s", definitions, re.MULTILINE)
print("Challenge imports the shared model and scalar definitions.")
