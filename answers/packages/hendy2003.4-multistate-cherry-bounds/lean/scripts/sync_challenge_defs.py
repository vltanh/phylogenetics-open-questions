#!/usr/bin/env python3
"""Keep the independent Challenge definitions literal; --check never writes."""
from pathlib import Path
import argparse

root = Path(__file__).resolve().parents[2]
parser = argparse.ArgumentParser()
parser.add_argument("--check", action="store_true")
args = parser.parse_args()
start, end = "-- BEGIN SHARED DEFINITIONS\n", "-- END SHARED DEFINITIONS"
source = (root / "lean/CherryBounds/Defs.lean").read_text()
path = root / "lean/palomar/CherryBounds/Challenge.lean"
target = path.read_text()
shared = source.split(start, 1)[1].split(end, 1)[0]
current = target.split(start, 1)[1].split(end, 1)[0]
if args.check:
    assert current == shared, "Independent definition block differs"
    print("Shared definitions match exactly; no Lean invocation.")
else:
    path.write_text(target.split(start, 1)[0] + start + shared + end + target.split(end, 1)[1])
    print("Synchronized independent definitions; no Lean invocation.")
