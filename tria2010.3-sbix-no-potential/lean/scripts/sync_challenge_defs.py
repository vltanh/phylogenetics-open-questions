#!/usr/bin/env python3
"""Keep the standalone challenge's definitions byte-identical to Defs.lean."""
from pathlib import Path
import argparse
root = Path(__file__).resolve().parents[1]
p = root / 'palomar/SBiX/Challenge.lean'
start, stop = '-- BEGIN SHARED DEFINITIONS\n', '-- END SHARED DEFINITIONS\n'
defs = (root / 'SBiX/Defs.lean').read_text()
body = defs[defs.index('namespace SBiX'):]
seq = (root / 'SBiX/Sequences.lean').read_text()
body += '\n' + seq.split('-- BEGIN SEQUENCE DEFINITIONS\n', 1)[1].split('-- END SEQUENCE DEFINITIONS\n', 1)[0]
s = p.read_text()
a, rest = s.split(start, 1)
old, b = rest.split(stop, 1)
want = a + start + body + stop + b
parser=argparse.ArgumentParser();parser.add_argument('--check',action='store_true')
args=parser.parse_args()
if args.check:
    assert old == body, 'Challenge definitions differ from Defs.lean'
    print('Challenge definitions are byte-identical to Defs.lean.')
else:
    p.write_text(want)
