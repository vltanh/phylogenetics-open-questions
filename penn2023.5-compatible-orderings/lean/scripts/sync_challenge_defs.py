#!/usr/bin/env python3
"""Check the standalone Challenge uses exactly the library definitions."""
from pathlib import Path
root = Path(__file__).resolve().parents[1]
start, end = "-- BEGIN SHARED DEFINITIONS\n", "-- END SHARED DEFINITIONS"
def shared(path):
    return path.read_text().split(start, 1)[1].split(end, 1)[0]
a = shared(root / "CompatibleOrderings/Defs.lean")
b = shared(root / "palomar/CompatibleOrderings/Challenge.lean")
assert a == b, "Challenge definitions differ from the library"
print("Challenge definitions are identical to the library")
