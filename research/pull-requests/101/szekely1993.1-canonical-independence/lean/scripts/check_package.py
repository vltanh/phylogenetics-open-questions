#!/usr/bin/env python3
"""Static submission-boundary checks; this script does not invoke Lean."""

import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PALOMAR = ROOT / "palomar" / "CanonicalIndependence"


def strip_comments(source: str) -> str:
    """Remove Lean's nested block and line comments, preserving line boundaries."""
    out = []
    i = depth = 0
    while i < len(source):
        if source.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and source.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            if source[i] == "\n":
                out.append("\n")
            i += 1
        elif source.startswith("--", i):
            j = source.find("\n", i)
            i = len(source) if j < 0 else j
        else:
            out.append(source[i])
            i += 1
    assert depth == 0, "Unterminated block comment"
    return "".join(out)


def statements(source: str) -> dict[str, str]:
    matches = re.findall(r"(?ms)^theorem\s+(\w+)(.*?)\s*:=\s*by", source)
    assert len({name for name, _ in matches}) == len(matches)
    return {name: re.sub(r"\s+", " ", body).strip() for name, body in matches}


def main() -> None:
    subprocess.run(
        [sys.executable, str(ROOT / "scripts" / "sync_challenge_defs.py"), "--check"],
        check=True,
    )
    challenge = strip_comments((PALOMAR / "Challenge.lean").read_text())
    solution = strip_comments((PALOMAR / "Solution.lean").read_text())
    assert re.findall(r"(?m)^import\s+(.+)$", challenge) == ["Mathlib"]
    expected = statements(challenge)
    assert len(expected) == 12
    assert expected == statements(solution), "Challenge/Solution statement mismatch"
    assert len(re.findall(r"\bsorry\b", challenge)) == len(expected)
    config = json.loads((PALOMAR / "comparator.json").read_text())
    assert config["challenge_module"] == "CanonicalIndependence.Challenge"
    assert config["solution_module"] == "CanonicalIndependence.Solution"
    assert config["theorem_names"] == [
        "CanonicalIndependenceChallenge." + name for name in expected
    ]
    assert config["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
    assert config["enable_nanoda"] is True
    sources = list((ROOT / "CanonicalIndependence").glob("*.lean")) + [PALOMAR / "Solution.lean"]
    for path in sources:
        executable = strip_comments(path.read_text())
        assert not re.search(r"\b(sorry|admit|axiom|unsafe)\b", executable), path
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    mathlib = next(item for item in manifest["packages"] if item["name"] == "mathlib")
    assert mathlib["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
    assert (ROOT / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
    print(f"PASS: {len(expected)} matching targets; {len(sources)} admission-free library/Solution files; pinned dependencies.")
    print("Static source inspection only: Lean, Comparator, NanoDa, and axiom audit were not run.")


if __name__ == "__main__":
    main()
