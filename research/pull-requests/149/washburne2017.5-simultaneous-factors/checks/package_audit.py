#!/usr/bin/env python3
"""Static packaging checks only: this does not elaborate or kernel-check Lean."""
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
PAL = LEAN / "palomar" / "SimultaneousFactors"


def shared(text):
    return text.split("-- BEGIN SHARED DEFINITIONS\n", 1)[1].split("-- END SHARED DEFINITIONS", 1)[0]


def strip_comments(text):
    # Nested block comments are legal in Lean; handle nesting rather than a regex.
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1; i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1; i += 2
        elif depth:
            i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = len(text) if j < 0 else j
        else:
            out.append(text[i]); i += 1
    assert depth == 0, "Unclosed block comment"
    return "".join(out)


def signatures(text):
    return {m.group(1): m.group(0)[:-len(" := by")] for m in
            re.finditer(r"^theorem (\w+)\b[\s\S]*? := by", text, re.M)}


def main():
    defs = (LEAN / "SimultaneousFactors" / "Defs.lean").read_text()
    challenge = (PAL / "Challenge.lean").read_text()
    solution = (PAL / "Solution.lean").read_text()
    assert shared(defs) == shared(challenge), "Copied definitions drifted"
    assert re.findall(r"^import (.+)$", challenge, re.M) == ["Mathlib"]
    assert "Challenge" not in "\n".join(re.findall(r"^import (.+)$", solution, re.M))
    cs, ss = signatures(challenge), signatures(solution)
    assert cs == ss, "Challenge/Solution theorem signatures differ"
    targets = json.loads((ROOT / "checks" / "targets.json").read_text())
    assert set(cs) == {t[1] for t in targets}
    config = json.loads((PAL / "comparator.json").read_text())
    assert config["theorem_names"] == ["SimultaneousFactorsChallenge." + t[1] for t in targets]
    proof_files = list((LEAN / "SimultaneousFactors").glob("*.lean")) + [PAL / "Solution.lean"]
    for path in proof_files:
        code = strip_comments(path.read_text())
        assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b", code), path
    assert len(re.findall(r"\bsorry\b", strip_comments(challenge))) == len(targets)
    manifest = json.loads((LEAN / "lake-manifest.json").read_text())
    assert manifest["name"] == "SimultaneousFactors"
    audit = (LEAN / "scripts" / "Audit.lean").read_text()
    for path in (LEAN / "SimultaneousFactors").glob("*.lean"):
        assert f"import all SimultaneousFactors.{path.stem}" in audit
    assert "throwError" in audit and "standardAxioms" in audit
    for t in targets:
        assert "``SimultaneousFactors." + t[1] in audit
        assert "``SimultaneousFactorsChallenge." + t[1] in audit
    report = {"status": "passed", "targets": len(targets), "shared_definitions": "literal match",
              "signatures": "literal match", "proof_holes_outside_challenge": 0,
              "lean_compiled": False, "kernel_verified": False, "comparator_run": False}
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
