#!/usr/bin/env python3
"""Copy or check the independent Challenge definitions against the implementation."""
import argparse
from pathlib import Path

p = argparse.ArgumentParser()
p.add_argument("--check", action="store_true")
args = p.parse_args()
root = Path(__file__).resolve().parents[1]
source = (root / "UniformEdit/Defs.lean").read_text()
target = root / "palomar/UniformEdit/Challenge.lean"
text = target.read_text()
start = "-- BEGIN COPIED DEFINITIONS\n"
end = "-- END COPIED DEFINITIONS\n"
old = text.split(start, 1)[1].split(end, 1)[0]
if args.check:
    if old != source:
        raise SystemExit("Challenge definitions differ from UniformEdit/Defs.lean")
    print("Challenge definitions are byte-identical to UniformEdit/Defs.lean")
else:
    target.write_text(text.replace(start + old + end, start + source + end, 1))
