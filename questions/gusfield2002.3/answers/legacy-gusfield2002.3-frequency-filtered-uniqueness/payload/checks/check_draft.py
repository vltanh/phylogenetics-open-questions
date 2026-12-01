#!/usr/bin/env python3
"""Static synchronization checks only. Does not invoke or replace Lean."""
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / "lean"
PALOMAR = LEAN / "palomar/FrequencyUniqueness"


def strip_comments(text):
    text = re.sub(r"/\-.*?\-/", "", text, flags=re.S)
    return re.sub(r"--[^\n]*", "", text)


def signatures(path):
    text = strip_comments(path.read_text())
    return {m.group(1): " ".join(m.group(2).split()) for m in re.finditer(
        r"(?m)^theorem\s+(\w+)\s+(.*?)\s*:=\s*by", text, re.S)}


def main():
    defs = (LEAN / "FrequencyUniqueness/Defs.lean").read_text()
    challenge = (PALOMAR / "Challenge.lean").read_text()
    begin, end = "-- BEGIN SHARED DEFINITIONS\n", "-- END SHARED DEFINITIONS\n"
    block = lambda s: s[s.index(begin):s.index(end)+len(end)]
    assert block(defs) == block(challenge)
    cs, ss = signatures(PALOMAR / "Challenge.lean"), signatures(PALOMAR / "Solution.lean")
    assert cs == ss
    config = json.loads((PALOMAR / "comparator.json").read_text())
    assert set(config["theorem_names"]) == {"FrequencyUniquenessChallenge." + n for n in cs}
    assert len(re.findall(r"\bsorry\b", strip_comments(challenge))) == len(cs)
    proved = list((LEAN / "FrequencyUniqueness").glob("*.lean")) + [PALOMAR / "Solution.lean"]
    for path in proved:
        code = strip_comments(path.read_text())
        assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", code), path
    assert config["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
    assert config["enable_nanoda"] is True
    print(json.dumps({
        "static_checks": "passed",
        "matching_challenge_solution_targets": len(cs),
        "library_modules": len(proved)-1,
        "copied_definitions": "identical",
        "intentional_challenge_holes": len(cs),
        "proof_source_holes_or_extra_axioms": 0,
        "kernel_check": "not run; source checks do not certify elaboration or axioms"
    }, indent=2))


if __name__ == "__main__":
    main()
