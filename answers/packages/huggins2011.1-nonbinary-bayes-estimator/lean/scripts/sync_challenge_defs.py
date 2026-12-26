#!/usr/bin/env python3
"""Keep Challenge/Solution definitions byte-for-byte aligned with the proof modules."""
from pathlib import Path
import argparse
ROOT = Path(__file__).resolve().parents[1]
START = '-- BEGIN SHARED DEFINITIONS\n'
END = '-- END SHARED DEFINITIONS\n'

def body(path):
    s = path.read_text()
    return s.split('namespace BayesPath\n', 1)[1].rsplit('end BayesPath', 1)[0].strip() + '\n'

expected = body(ROOT/'BayesPath/Core.lean') + '\n' + body(ROOT/'BayesPath/Defs.lean')
parser = argparse.ArgumentParser()
parser.add_argument('--check', action='store_true')
args = parser.parse_args()
for name in ['Challenge', 'Solution']:
    path = ROOT/f'palomar/BayesPath/{name}.lean'
    s = path.read_text()
    before, rest = s.split(START, 1)
    old, after = rest.split(END, 1)
    if args.check:
        assert old == expected, f'{name}: definitions differ'
    else:
        path.write_text(before+START+expected+END+after)
print('Shared definitions match Core.lean and Defs.lean.')
