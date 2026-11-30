#!/usr/bin/env python3
"""Ensure the independent Challenge copies the actual semantic definitions."""
from pathlib import Path
import sys
p = Path(__file__).resolve().parents[1]
bits = (p / 'IndexSpectra/Bits.lean').read_text()
weight = bits[bits.index('/-- Number of one-bits'):bits.index('@[simp] theorem weight_zero')].strip()
defs = (p / 'IndexSpectra/Defs.lean').read_text().split('namespace IndexSpectra\n', 1)[1].rsplit('end IndexSpectra', 1)[0].strip()
shared = 'namespace IndexSpectra\n\n' + weight + '\n\n' + defs + '\n\nend IndexSpectra\n'
f = p / 'palomar/IndexSpectra/Challenge.lean'
s = f.read_text()
start = s.index('-- BEGIN SHARED DEFINITIONS\n') + len('-- BEGIN SHARED DEFINITIONS\n')
end = s.index('-- END SHARED DEFINITIONS\n')
if '--check' in sys.argv:
    if s[start:end] != shared:
        raise SystemExit('Challenge semantic definitions differ from the library')
    print('Challenge semantic definitions exactly match the library')
else:
    f.write_text(s[:start] + shared + s[end:])
