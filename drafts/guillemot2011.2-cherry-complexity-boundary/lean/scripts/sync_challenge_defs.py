#!/usr/bin/env python3
"""Copy the exact shared definition block, or check it. Does not invoke Lean."""
import argparse
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--check", action="store_true")
args = parser.parse_args()
root = Path(__file__).resolve().parents[1]
source = (root / "CherryBoundary/Defs.lean").read_text()
path = root / "palomar/CherryBoundary/Challenge.lean"
challenge = path.read_text()
begin = "-- BEGIN SHARED DEFINITIONS\n"
end = "-- END SHARED DEFINITIONS\n"

def block(text):
    assert text.count(begin) == text.count(end) == 1
    return text.split(begin)[1].split(end)[0]

if args.check:
    assert block(source) == block(challenge), "Shared definitions differ"
    print("PASS: exact shared definition block")
else:
    before, rest = challenge.split(begin)
    _, after = rest.split(end)
    path.write_text(before + begin + block(source) + end + after)
    print("Copied shared definitions")
