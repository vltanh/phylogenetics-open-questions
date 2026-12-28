#!/usr/bin/env python3
"""Copy or check literal independent definitions, without invoking Lean."""
from pathlib import Path
import argparse

parser=argparse.ArgumentParser()
parser.add_argument('--check',action='store_true')
args=parser.parse_args()
root=Path(__file__).resolve().parents[1]
source=(root/'ClockSearch/Defs.lean').read_text()
path=root/'palomar/ClockSearch/Challenge.lean'
challenge=path.read_text()
start='-- BEGIN SHARED DEFINITIONS\n';end='-- END SHARED DEFINITIONS'
block=source.split(start,1)[1].split(end,1)[0]
existing=challenge.split(start,1)[1].split(end,1)[0]
if args.check:
    assert block==existing,'Definition mismatch'
    print('Shared definitions match exactly; no Lean invocation.')
else:
    path.write_text(challenge.split(start,1)[0]+start+block+end+challenge.split(end,1)[1])
