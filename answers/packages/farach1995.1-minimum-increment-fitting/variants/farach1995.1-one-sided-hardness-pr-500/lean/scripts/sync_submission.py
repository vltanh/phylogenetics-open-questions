#!/usr/bin/env python3
"""Check that standalone Challenge and Solution mirror the library source."""
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
defs = (root / "OneSided/Defs.lean").read_text()
main = (root / "OneSided/Main.lean").read_text()
challenge = (root / "palomar/OneSided/Challenge.lean").read_text()
solution = (root / "palomar/OneSided/Solution.lean").read_text()
assert challenge.startswith(defs)
assert solution == defs + "\n" + main.removeprefix("import OneSided.Defs\n")
for name in ["clip_complete","guarded_interval","false_choice","propagate_small","small_radius","relaxed_sound","clipped_sound","gap_transfer"]:
    prefix = "theorem " + name + " "
    assert prefix in main and prefix in challenge
    assert main.split(prefix, 1)[1].split(":= by", 1)[0] == challenge.split(prefix, 1)[1].split(":= by", 1)[0]
assert not re.search(r"\bsorry\b", main)
print("Definition and statement synchronization passed.")
