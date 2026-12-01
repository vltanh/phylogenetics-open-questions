#!/usr/bin/env python3
"""Keep the standalone Challenge's definitions byte-identical to the library's.

Without --check, update only the marked definition block. This does not alter statements.
"""
from pathlib import Path
import argparse

LEAN = Path(__file__).resolve().parents[1]
CHALLENGE = LEAN / "palomar/WatermanCandidates/Challenge.lean"
BEGIN = "-- BEGIN SHARED DEFINITIONS\n"
END = "-- END SHARED DEFINITIONS\n"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    expected = (LEAN / "WatermanCandidates/Defs.lean").read_text()
    expected = expected.removeprefix("import Mathlib\n").strip() + "\n"
    original = CHALLENGE.read_text()
    before, rest = original.split(BEGIN, 1)
    actual, after = rest.split(END, 1)
    if args.check:
        assert actual == expected, "Challenge definition copy differs from Defs.lean"
        print("Challenge definitions match the library byte-for-byte.")
    else:
        CHALLENGE.write_text(before + BEGIN + expected + END + after)


if __name__ == "__main__":
    main()
