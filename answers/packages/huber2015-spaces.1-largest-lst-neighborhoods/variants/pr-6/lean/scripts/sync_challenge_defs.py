#!/usr/bin/env python3
"""Check or synchronize the challenge's independent definitions."""
import argparse
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument("--check", action="store_true")
args = parser.parse_args()
root = Path(__file__).resolve().parents[1]
defs = (root / "LSTExtremum/Defs.lean").read_text().rstrip()
challenge_path = root / "palomar/LSTExtremum/Challenge.lean"
challenge = challenge_path.read_text()
prefix, separator, targets = challenge.partition("namespace LSTExtremumChallenge")
assert separator, "Challenge target namespace missing"
if args.check:
    assert prefix.rstrip() == defs, "Challenge definitions differ from Defs.lean"
    print("Challenge definitions match Defs.lean exactly.")
else:
    challenge_path.write_text(defs + "\n\n" + separator + targets)
