#!/usr/bin/env python3
"""Source-level checks only; this is not Lean elaboration or a kernel audit."""
from pathlib import Path
import json
import re
from sync_challenge import ROOT, TARGETS, explicit_arguments, header


def strip_comments(text):
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    return re.sub(r"--[^\n]*", "", text)


def main():
    defs = (ROOT / "MismatchSurvival/Defs.lean").read_text()
    assembly = (ROOT / "MismatchSurvival/Assembly.lean").read_text()
    counting = (ROOT / "MismatchSurvival/Counting.lean").read_text()
    main_source = (ROOT / "MismatchSurvival/Main.lean").read_text() + "\n" + assembly + "\n" + counting
    base = ROOT / "palomar/MismatchSurvival"
    challenge = (base / "Challenge.lean").read_text()
    solution = (base / "Solution.lean").read_text()
    shared = lambda s: s.split("-- BEGIN SHARED DEFINITIONS\n", 1)[1].split(
        "-- END SHARED DEFINITIONS", 1)[0]
    assert shared(defs) == shared(challenge), "copied definitions diverged"
    assembly_shared = lambda s: s.split("-- BEGIN ASSEMBLY DEFINITIONS\n", 1)[1].split(
        "-- END ASSEMBLY DEFINITIONS", 1)[0]
    assert assembly_shared(assembly) == assembly_shared(challenge), "raw-world definitions diverged"
    counting_shared = lambda s: s.split("-- BEGIN COUNTING DEFINITIONS\n", 1)[1].split(
        "-- END COUNTING DEFINITIONS", 1)[0]
    assert counting_shared(counting) == counting_shared(challenge), "counting definitions diverged"
    assert "MismatchSurvival.Counting" not in challenge
    assert "MismatchSurvival.Main" not in challenge
    assert "MismatchSurvival.Assembly" not in challenge
    assert "MismatchSurvival.Solution" not in challenge
    for name in TARGETS:
        assert header(main_source, name) == header(challenge, name) == header(solution, name)
        args = " ".join(explicit_arguments(header(main_source, name), name))
        assert "exact MismatchSurvival." + name + " " + args in solution
    for path in [ROOT / "MismatchSurvival/Defs.lean", ROOT / "MismatchSurvival/Main.lean",
                 ROOT / "MismatchSurvival/Assembly.lean", ROOT / "MismatchSurvival/Counting.lean",
                 base / "Solution.lean"]:
        code = strip_comments(path.read_text())
        assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", code), path
    code = strip_comments(challenge)
    assert len(re.findall(r"\bsorry\b", code)) == len(TARGETS)
    config = json.loads((base / "comparator.json").read_text())
    assert config["theorem_names"] == ["MismatchSurvivalChallenge." + n for n in TARGETS]
    result = {"targets": len(TARGETS), "definitions": "byte-identical",
              "declarations": "byte-identical headers",
              "proofs": "no admission or new-axiom commands found",
              "challenge": "independent definitions and intentional placeholders only",
              "lean_compilation": "not run", "result": "PASS"}
    (ROOT.parent / "checks/static-audit.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
