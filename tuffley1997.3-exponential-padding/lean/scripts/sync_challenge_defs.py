#!/usr/bin/env python3
"""Copy/check independent model and scalar definitions; never import project proofs."""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
BEGIN = "-- BEGIN SHARED DEFINITIONS\n"
END = "-- END SHARED DEFINITIONS\n"
defs = (ROOT / "Padding/Defs.lean").read_text().removeprefix("import Mathlib\n")
scalar = (ROOT / "Padding/Scalar.lean").read_text()
scalar = scalar[scalar.index("noncomputable def largeUpper"):scalar.index("theorem power_padding_bound")]
shared = defs+"\nnamespace Padding\n\n"+scalar+"\nend Padding\n"
path = ROOT / "palomar/Padding/Challenge.lean"
old = path.read_text()
i, j = old.index(BEGIN)+len(BEGIN), old.index(END)
if "--check" in sys.argv:
    assert old[i:j] == shared, "Challenge definitions differ from the library"
    print("Challenge model and scalar definitions match exactly.")
else:
    path.write_text(old[:i]+shared+old[j:])

