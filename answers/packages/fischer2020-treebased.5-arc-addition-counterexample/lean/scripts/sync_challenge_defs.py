#!/usr/bin/env python3
"""Keep the standalone Palomar definitions identical to the library source."""
from pathlib import Path
import argparse

root = Path(__file__).resolve().parents[1]
defs = (root / "RootedArcAddition/Defs.lean").read_text().removeprefix("import Mathlib\n\n")
target = root / "palomar/RootedArcAddition/Challenge.lean"
text = target.read_text()
begin = "-- BEGIN SHARED DEFINITIONS\n"
end = "-- END SHARED DEFINITIONS\n"
before, rest = text.split(begin, 1)
current, after = rest.split(end, 1)
parser = argparse.ArgumentParser()
parser.add_argument("--check", action="store_true")
args = parser.parse_args()
if args.check:
    if current != defs:
        raise SystemExit("FAIL: Challenge definitions differ from Defs.lean")
    print("PASS: Challenge definitions match Defs.lean byte for byte")
else:
    target.write_text(before + begin + defs + end + after)
    print("Synchronized Challenge definitions")
