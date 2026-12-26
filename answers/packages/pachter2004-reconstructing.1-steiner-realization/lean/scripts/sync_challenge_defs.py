#!/usr/bin/env python3
"""Synchronize or check literal independent Challenge definitions."""
from pathlib import Path
import argparse

root = Path(__file__).resolve().parents[1]
defs = (root / "SteinerRealization/Defs.lean").read_text()
path = root / "palomar/SteinerRealization/Challenge.lean"
source = path.read_text()
start = "-- BEGIN SHARED DEFINITIONS\n"
end = "-- END SHARED DEFINITIONS\n"
before, rest = source.split(start, 1)
shared, after = rest.split(end, 1)
parser = argparse.ArgumentParser()
parser.add_argument("--check", action="store_true")
args = parser.parse_args()
if args.check:
    if shared != defs:
        raise SystemExit("Challenge definitions differ from Defs.lean")
    print("Independent Challenge definitions match exactly.")
else:
    path.write_text(before + start + defs + end + after)
