#!/usr/bin/env python3
"""Keep the statement-only Challenge's definitions identical to the library definitions."""
from pathlib import Path
import argparse
p = Path(__file__).resolve().parents[1]
defs = (p / "EditNormalization/Defs.lean").read_text()
binary = (p / "EditNormalization/BinaryOperations.lean").read_text()
binary_def = binary.split("namespace EditNormalization\n", 1)[1].split(
    "\nnamespace Restricted", 1
)[0].strip()
expected = (defs.rstrip() + "\n\nnamespace EditNormalization\n\n" + binary_def
            + "\n\nend EditNormalization\n")
challenge_path = p / "palomar/EditNormalization/Challenge.lean"
challenge = challenge_path.read_text()
marker = "/-! Independent Palomar targets."
parser = argparse.ArgumentParser()
parser.add_argument("--check", action="store_true")
args = parser.parse_args()
if args.check:
    assert challenge.split(marker)[0].rstrip() == expected.rstrip(), "Challenge definitions differ"
    print("Challenge definitions exactly match Defs.lean and BinaryAlphabet (including module syntax).")
else:
    challenge_path.write_text(expected + "\n" + marker + challenge.split(marker, 1)[1])
