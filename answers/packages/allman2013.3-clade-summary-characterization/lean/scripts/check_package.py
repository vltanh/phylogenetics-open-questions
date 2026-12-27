#!/usr/bin/env python3
"""Static package checks only: deliberately does not invoke Lean or Lake."""
import hashlib
import json
from pathlib import Path
import re

LEAN = Path(__file__).resolve().parents[1]
PACKAGE = LEAN / "palomar" / "CladeSummary"
challenge = (PACKAGE / "Challenge.lean").read_text()
solution = (PACKAGE / "Solution.lean").read_text()
definitions = (LEAN / "CladeSummary" / "Defs.lean").read_text()
config = json.loads((PACKAGE / "comparator.json").read_text())


def strip_comments(text):
    text = re.sub(r"/-[\s\S]*?-/", "", text)
    return re.sub(r"--[^\n]*", "", text)


def signatures(text):
    return {name: " ".join(signature.split())
            for name, signature in re.findall(r"(?m)^theorem\s+(\w+)\s*([\s\S]*?)\s*:=\s*by", text)}


ch = signatures(challenge)
so = signatures(solution)
assert ch == so, "Challenge/Solution theorem signatures differ"
assert config["theorem_names"] == ["CladeSummaryChallenge." + name for name in ch]
assert re.findall(r"(?m)^import\s+(\S+)", challenge) == ["CladeSummary.Defs"]
assert not re.search(r"(?m)^\s*(theorem|lemma|axiom|constant)\b", strip_comments(definitions))
assert len(re.findall(r"\bsorry\b", strip_comments(challenge))) == len(ch)
checked = list((LEAN / "CladeSummary").glob("*.lean")) + [LEAN / "CladeSummary.lean", PACKAGE / "Solution.lean"]
for path in checked:
    code = strip_comments(path.read_text())
    assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", code), path
    assert "CladeSummary.Challenge" not in code, path
report = {
    "status": "passed",
    "kind": "static source inspection only",
    "theorems": len(ch),
    "matching_signatures": True,
    "challenge_imports_definitions_only": True,
    "proof_admissions": 0,
    "custom_axioms": 0,
    "lean_compilation": "not performed",
    "comparator": "not run",
    "sha256": {str(p.relative_to(LEAN)): hashlib.sha256(p.read_bytes()).hexdigest() for p in checked},
}
(LEAN.parent / "checks" / "static_package.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps({k: v for k, v in report.items() if k != "sha256"}, indent=2))
