#!/usr/bin/env python3
"""Copy the shared definitions into the standalone Challenge, or check equality."""
import argparse
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument("--check", action="store_true")
args = parser.parse_args()
root = Path(__file__).resolve().parents[1]
defs = root / "PAMTraps/Defs.lean"
challenge = root / "palomar/PAMTraps/Challenge.lean"
begin, end = "-- BEGIN SHARED DEFINITIONS\n", "-- END SHARED DEFINITIONS"
body = defs.read_text().split(begin, 1)[1].split(end, 1)[0]
before, tail = challenge.read_text().split(begin, 1)
old, after = tail.split(end, 1)
if args.check:
    if old != body:
        raise SystemExit("Challenge definitions differ from the proof library")
    print("Challenge definitions match the proof library exactly")
else:
    challenge.write_text(before + begin + body + end + after)
