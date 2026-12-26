#!/usr/bin/env python3
"""Copy the exact public definitions into the independent Palomar Challenge."""
import argparse
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BEGIN = "-- BEGIN SHARED DEFINITIONS\n"
END = "-- END SHARED DEFINITIONS\n"


def bounds(text):
    assert text.count(BEGIN) == text.count(END) == 1
    i = text.index(BEGIN)
    j = text.index(END) + len(END)
    assert i < j
    return i, j


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    source = (ROOT / "DistinctPhylogeny/Defs.lean").read_text()
    destination = ROOT / "palomar/DistinctPhylogeny/Challenge.lean"
    challenge = destination.read_text()
    i, j = bounds(source)
    a, b = bounds(challenge)
    if args.check:
        if source[i:j] != challenge[a:b]:
            raise SystemExit("Challenge definitions differ from Defs.lean")
        print("Challenge definitions match Defs.lean exactly.")
    else:
        destination.write_text(challenge[:a] + source[i:j] + challenge[b:])
        print("Copied public definitions to Challenge.lean.")
