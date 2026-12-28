#!/usr/bin/env python3
"""Refresh only the definition snapshot in the independent Challenge."""
from pathlib import Path
root=Path(__file__).resolve().parents[1]
p=root/'palomar/InvariantInfo/Challenge.lean'
s=p.read_text()
start=s.index('import Mathlib')
end=s.index('\nopen Filter InvariantInfo',start)
s=s[:start]+(root/'InvariantInfo/Defs.lean').read_text()+s[end:]
p.write_text(s)
