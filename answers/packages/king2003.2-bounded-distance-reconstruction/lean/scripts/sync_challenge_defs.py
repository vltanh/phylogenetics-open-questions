#!/usr/bin/env python3
"""Copy/check both exact standalone definition blocks. Does not invoke Lean."""
import argparse
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--check", action="store_true")
args = parser.parse_args()
root = Path(__file__).resolve().parents[1]
challenge_path = root / "palomar/BoundedReconstruction/Challenge.lean"
challenge = challenge_path.read_text()

for filename, kind in (("Defs.lean", "DEFINITIONS"), ("LowerDefs.lean", "LOWER DEFINITIONS")):
    source = (root / "BoundedReconstruction" / filename).read_text()
    begin, end = f"-- BEGIN SHARED {kind}\n", f"-- END SHARED {kind}\n"
    assert source.count(begin) == source.count(end) == 1
    assert challenge.count(begin) == challenge.count(end) == 1
    expected = source.split(begin)[1].split(end)[0]
    before, rest = challenge.split(begin)
    observed, after = rest.split(end)
    if args.check:
        assert observed == expected, f"Definition block differs: {filename}"
    else:
        challenge = before + begin + expected + end + after

if args.check:
    print("PASS: both shared definition blocks are byte-exact")
else:
    challenge_path.write_text(challenge)
    print("Copied both shared definition blocks")
