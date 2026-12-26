#!/usr/bin/env python3
"""Generate/check a standalone Challenge with byte-identical definitions/types.
The Challenge imports Mathlib only, never the proof development or Solution.
"""
from pathlib import Path
import re
import sys
ROOT = Path(__file__).resolve().parent.parent
DEFS = ROOT/'RFEnvelopes/Defs.lean'
SOL = ROOT/'palomar/RFEnvelopes/Solution.lean'
CHAL = ROOT/'palomar/RFEnvelopes/Challenge.lean'
BEGIN,END = '-- BEGIN SHARED DEFINITIONS\n','-- END SHARED DEFINITIONS\n'

def expected():
    text = DEFS.read_text()
    block = text[text.index(BEGIN):text.index(END)+len(END)]
    targets = []
    for m in re.finditer(r'-- BEGIN TARGET (\w+)\n(.*?)-- END TARGET \1',SOL.read_text(),re.S):
        name,body = m.groups()
        statement = body.split(':= by',1)[0].strip()
        targets.append(f'-- BEGIN TARGET {name}\n{statement}:= by\n  sorry\n-- END TARGET {name}\n')
    assert len(targets) == 7
    return ('import Mathlib\n\n/-! Standalone Palomar Challenge. The seven deliberate holes are\n'
            'confined to this file. All other Lean sources contain draft proof terms. -/\n\n'
            +block+'\nnamespace RFEnvelopesChallenge\nopen RFEnvelopes RFEnvelopes.Tree\n\n'
            +'\n'.join(targets)+'\nend RFEnvelopesChallenge\n')

if __name__ == '__main__':
    body = expected()
    if '--check' in sys.argv:
        assert CHAL.read_text() == body, 'Challenge differs; run sync_challenge_defs.py'
        print('PASS: standalone Challenge definitions and seven statement types match')
    else:
        CHAL.write_text(body)
        print('Wrote standalone Challenge')
