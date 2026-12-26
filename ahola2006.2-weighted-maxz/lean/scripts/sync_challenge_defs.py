#!/usr/bin/env python3
"""Synchronize or check independent Challenge definitions and source invariants."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
START = "-- BEGIN SHARED DEFINITIONS\n"
END = "-- END SHARED DEFINITIONS"


def shared(text):
    return text.split(START, 1)[1].split(END, 1)[0]


def headers(text):
    return {
        match.group(1): match.group(0).split(":= by", 1)[0].strip()
        for match in re.finditer(r"(?m)^theorem\s+(\w+)\b[\s\S]*?:= by", text)
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    definitions = (ROOT / "WeightedMaxZ/Defs.lean").read_text()
    challenge_path = ROOT / "palomar/WeightedMaxZ/Challenge.lean"
    challenge = challenge_path.read_text()
    solution = (ROOT / "palomar/WeightedMaxZ/Solution.lean").read_text()
    if args.check:
        assert shared(challenge) == shared(definitions), "Challenge definitions differ"
    else:
        challenge = (challenge.split(START, 1)[0] + START + shared(definitions) +
                     END + challenge.split(END, 1)[1])
        challenge_path.write_text(challenge)
    assert headers(challenge) == headers(solution), "Challenge/Solution target headers differ"
    comparator = json.loads((ROOT / "palomar/WeightedMaxZ/comparator.json").read_text())
    targets = ["WeightedMaxZChallenge." + name for name in headers(challenge)]
    assert targets == comparator["theorem_names"], "Comparator target list differs"
    assert "public import Mathlib\n" in challenge
    assert not re.search(r"(?m)^public import WeightedMaxZ", challenge)
    for path in [*sorted((ROOT / "WeightedMaxZ").glob("*.lean")),
                 ROOT / "palomar/WeightedMaxZ/Solution.lean"]:
        source = path.read_text()
        source = re.sub(r"/-[\s\S]*?-/", "", source)
        source = re.sub(r"--[^\n]*", "", source)
        assert not re.search(r"\b(sorry|admit|axiom)\b", source), str(path)
        assert source.lstrip().startswith("module"), str(path)
    assert challenge.count("\n  sorry\n") == len(targets)
    for path in ROOT.rglob("*.lean"):
        assert path.read_text().startswith("module\n"), str(path)
        assert len(path.read_text().splitlines()) <= 10000, str(path)
    assert len(challenge.splitlines()) <= 1000 and len(challenge.encode()) <= 102400
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    mathlib = next(x for x in manifest["packages"] if x["name"] == "mathlib")
    assert mathlib["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
    assert (ROOT / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
    print(f"Passed: shared definitions, {len(targets)} exact target headers, admission scan,")
    print("module/file limits and pinned dependencies. Lean was not compiled.")


if __name__ == "__main__":
    main()
