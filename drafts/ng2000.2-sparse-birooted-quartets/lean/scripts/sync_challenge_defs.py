#!/usr/bin/env python3
"""Copy/check independent Challenge definitions against the proof library."""
from pathlib import Path
import sys
root = Path(__file__).resolve().parent.parent
defs = (root / 'SparseBirooted/Defs.lean').read_text()
p = root / 'palomar/SparseBirooted/Challenge.lean'
marker = '-- END COPIED DEFINITIONS\n'
old = p.read_text()
prefix, tail = old.split(marker, 1)
expected = defs + '\n'
if '--check' in sys.argv:
    if prefix != expected:
        raise SystemExit('Challenge definitions differ from SparseBirooted/Defs.lean')
    print('Challenge definitions match the library verbatim.')
else:
    p.write_text(expected + marker + tail)
