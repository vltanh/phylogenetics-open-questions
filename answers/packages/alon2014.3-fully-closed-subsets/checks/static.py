#!/usr/bin/env python3
"""Check source boundaries and exact copied statements; does not run Lean."""
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
PACKAGE = LEAN / "palomar/ClosedQuartets"


def strip_comments(s):
    s = re.sub(r"/-[\s\S]*?-/", "", s)
    return re.sub(r"--[^\n]*", "", s)


def headers(s):
    return {m.group(1): m.group(0)[:-len(" := by")]
            for m in re.finditer(r"(?m)^theorem (\w+)\b[\s\S]*? := by", s)}


def main():
    challenge = (PACKAGE / "Challenge.lean").read_text()
    solution = (PACKAGE / "Solution.lean").read_text()
    defs = (LEAN / "ClosedQuartets/Defs.lean").read_text()
    copied = challenge.split("-- BEGIN SHARED DEFINITIONS\n", 1)[1].split("-- END SHARED DEFINITIONS", 1)[0]
    assert copied == defs[defs.index("namespace ClosedQuartets\n"):]
    ch, sh = headers(challenge), headers(solution)
    assert ch == sh
    configuration = json.loads((PACKAGE / "comparator.json").read_text())
    assert configuration["theorem_names"] == ["ClosedQuartetsChallenge." + name for name in ch]
    assert re.findall(r"(?m)^public import (\S+)", challenge) == ["Mathlib"]
    assert strip_comments(challenge).count("sorry") == len(ch)
    files = list((LEAN / "ClosedQuartets").glob("*.lean")) + [PACKAGE / "Solution.lean"]
    for path in files:
        text = path.read_text()
        assert text.startswith("module\n"), path
        assert "@[expose] public section" in text, path
        code = strip_comments(text)
        assert not re.search(r"\b(sorry|admit|axiom|constant|unsafe|native_decide)\b", code), path
    # Semantic declarations visibly retain their background hypothesis in both interfaces.
    semantic = ["new_support_completion", "slack_closed", "slack_all_subsets_closed",
                "local_slack_closed", "source_small_closed", "upgrade_source_witness"]
    assert all("background : SlimCompatibilityTheorem" in ch[name] for name in semantic)
    report = dict(status="passed", matched_targets=len(ch), copied_definitions="byte-for-byte",
                  proof_source_files=len(files), intentional_challenge_holes=len(ch),
                  solution_holes=0, custom_axioms=0,
                  semantic_background="explicit published-theorem hypothesis",
                  lean_compilation="not run", comparator="not run", nanoda="not run")
    (ROOT / "checks/static-report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
