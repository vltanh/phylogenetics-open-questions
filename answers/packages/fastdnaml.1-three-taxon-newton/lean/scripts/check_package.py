#!/usr/bin/env python3
"""Static statement/import audit only; does not invoke or certify Lean."""
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parents[1]
PAL = ROOT / "palomar" / "ThreeTaxonNewton"


def headers(text):
    return {m.group(1): re.sub(r"\s+", " ", m.group(0).removesuffix(" := by")).strip()
            for m in re.finditer(r"^theorem (\w+)\b[\s\S]*? := by", text, re.M)}


def without_comments(text):
    # The source uses unnested comments; remove them before checking admissions.
    return re.sub(r"--[^\n]*", "", re.sub(r"/-[\s\S]*?-/", "", text))


def main():
    challenge = (PAL / "Challenge.lean").read_text()
    solution = (PAL / "Solution.lean").read_text()
    assert headers(challenge) == headers(solution)
    assert re.findall(r"^import (.+)$", challenge, re.M) == ["ThreeTaxonNewton.Defs"]
    assert not re.search(r"^\s*(theorem|lemma|axiom)\b", (ROOT / "ThreeTaxonNewton" / "Defs.lean").read_text(), re.M)
    targets = json.loads((PAL / "comparator.json").read_text())["theorem_names"]
    assert targets == ["ThreeTaxonNewtonChallenge." + n for n in headers(challenge)]
    proof_files = list((ROOT / "ThreeTaxonNewton").glob("*.lean")) + [PAL / "Solution.lean"]
    for path in proof_files:
        assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", without_comments(path.read_text())), path
    assert len(re.findall(r"\bsorry\b", without_comments(challenge))) == len(targets)
    print(f"PASS: {len(targets)} matching Challenge/Solution targets; theorem-free canonical definitions;")
    print("      no proof admissions or custom axioms. Lean compilation remains pending.")


if __name__ == "__main__":
    main()
