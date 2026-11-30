#!/usr/bin/env python3
"""Synchronize the entire genuine definitions module into the independent Challenge."""
from pathlib import Path
import argparse
p = argparse.ArgumentParser(description=__doc__)
p.add_argument("--check", action="store_true")
a = p.parse_args()
root = Path(__file__).resolve().parents[1]
defs = (root / "SplitConsensus/Defs.lean").read_text()
path = root / "palomar/SplitConsensus/Challenge.lean"
text = path.read_text()
begin, end = "-- BEGIN SHARED DEFINITIONS\n", "-- END SHARED DEFINITIONS\n"
assert text.count(begin) == text.count(end) == 1
start, stop = text.index(begin) + len(begin), text.index(end)
if a.check:
    assert text[start:stop] == defs, "Challenge definitions differ; rerun this script"
    print("PASS: entire Defs.lean copied exactly into Challenge")
else:
    path.write_text(text[:start] + defs + text[stop:])
    print("Copied entire Defs.lean into Challenge")
