#!/usr/bin/env python3
"""Check or sync only the definitions, never alter Challenge statements."""
from pathlib import Path
import argparse

root = Path(__file__).resolve().parents[1]
defs = root / 'MTP2Information/Defs.lean'
challenge = root / 'palomar/MTP2Information/Challenge.lean'
start, end = '-- BEGIN SHARED DEFINITIONS', '-- END SHARED DEFINITIONS'
parser = argparse.ArgumentParser()
parser.add_argument('--check', action='store_true')
args = parser.parse_args()
source = defs.read_text().split(start, 1)[1].split(end, 1)[0]
text = challenge.read_text()
before, rest = text.split(start, 1)
current, after = rest.split(end, 1)
if args.check:
    assert source == current, 'Challenge definitions differ from Defs.lean'
    print('Challenge definitions match Defs.lean exactly.')
else:
    challenge.write_text(before + start + source + end + after)
    print('Synchronized Challenge definitions.')
