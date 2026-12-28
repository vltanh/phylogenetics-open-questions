#!/usr/bin/env python3
"""Synchronize independent definitions; check verbatim Challenge/Solution signatures."""
import argparse
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
START = "-- BEGIN SHARED DEFINITIONS\n"
END = "-- END SHARED DEFINITIONS\n"


def shared(text):
    assert text.count(START) == text.count(END) == 1
    begin = text.index(START)
    end = text.index(END) + len(END)
    return begin, end, text[begin:end]


def signatures(text):
    return dict((m[0], re.sub(r"\s+", " ", m[1]).strip())
                for m in re.findall(r"\btheorem\s+(\w+)(.*?)\s*:=\s*by", text, re.S))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    defs = (ROOT / "MinRSIE/Defs.lean").read_text()
    path = ROOT / "palomar/MinRSIE/Challenge.lean"
    challenge = path.read_text()
    i, j, previous = shared(challenge)
    desired = shared(defs)[2]
    if args.check:
        assert previous == desired, "Challenge definitions differ"
    else:
        challenge = challenge[:i] + desired + challenge[j:]
        path.write_text(challenge)
    solution = (ROOT / "palomar/MinRSIE/Solution.lean").read_text()
    assert signatures(challenge) == signatures(solution), "Challenge/Solution signature drift"
    assert len(signatures(challenge)) == 9
    print("Shared definitions and all nine theorem signatures agree.")


if __name__ == "__main__":
    main()
