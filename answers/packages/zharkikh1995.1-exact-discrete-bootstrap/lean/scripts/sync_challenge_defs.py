#!/usr/bin/env python3
"""Keep independent Challenge definitions byte-identical to the proof library."""
import argparse
from pathlib import Path
parser=argparse.ArgumentParser()
parser.add_argument('--check', action='store_true')
args=parser.parse_args()
root=Path(__file__).resolve().parents[1]
source=root/'DiscreteBootstrap/Defs.lean'
target=root/'palomar/DiscreteBootstrap/Challenge.lean'
start='-- BEGIN SHARED DEFINITIONS'
end='-- END SHARED DEFINITIONS'
def block(text):
    a=text.index(start); b=text.index(end)+len(end)
    return a,b,text[a:b]
s=source.read_text(); t=target.read_text()
_,_,expected=block(s)
a,b,actual=block(t)
if args.check:
    assert actual==expected, 'Challenge definitions differ from Defs.lean'
    print('Shared definitions match exactly.')
else:
    target.write_text(t[:a]+expected+t[b:])
