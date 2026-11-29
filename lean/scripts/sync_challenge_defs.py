#!/usr/bin/env python3
"""Keep the statement-only Challenge's definitions identical to the library definitions."""
from pathlib import Path
import argparse
p = Path(__file__).resolve().parents[1]
defs = (p / "EditNormalization/Defs.lean").read_text()
challenge_path = p / "palomar/EditNormalization/Challenge.lean"
challenge = challenge_path.read_text()
marker = "/-! The six independent Palomar targets."
parser = argparse.ArgumentParser()
parser.add_argument("--check", action="store_true")
args = parser.parse_args()
if args.check:
    assert challenge.split(marker)[0].rstrip() == defs.rstrip(), "Challenge definitions differ"
    print("Challenge definitions exactly match Defs.lean (including imports and module syntax).")
else:
    challenge_path.write_text(defs + "\n" + marker + challenge.split(marker, 1)[1])
