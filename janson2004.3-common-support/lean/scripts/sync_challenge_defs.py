#!/usr/bin/env python3
"""Check shared definitions and exact Challenge/Solution statement text."""
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
defs = (root / "CommonSupport/Defs.lean").read_text()
challenge_path = root / "palomar/CommonSupport/Challenge.lean"
challenge = challenge_path.read_text()
solution = (root / "palomar/CommonSupport/Solution.lean").read_text()
prefix, theorem_part = challenge.split("namespace CommonSupportChallenge", 1)
assert prefix.strip() == defs.strip(), "Challenge definitions differ from the library"
pattern = re.compile(r"theorem\s+(\w+)\s+(.*?)\s*:=\s*by", re.S)
challenge_types = dict(pattern.findall(theorem_part))
solution_types = dict(pattern.findall(solution))
assert challenge_types == solution_types, "Challenge and Solution theorem types differ"
print(f"Shared definitions and {len(challenge_types)} statement types agree exactly.")
