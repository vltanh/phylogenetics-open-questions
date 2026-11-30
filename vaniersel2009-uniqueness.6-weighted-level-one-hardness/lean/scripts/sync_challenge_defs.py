#!/usr/bin/env python3
"""Keep Challenge definitions and all three copies of target signatures aligned.

Run from any directory. Default copies definitions; --check only verifies.
This is a textual alignment check, not Lean compilation or kernel verification.
"""
from pathlib import Path
import json
import re
import sys

ROOT = Path(__file__).resolve().parent.parent
DEFS = ROOT / 'TripletHardness/Defs.lean'
CHALLENGE = ROOT / 'palomar/TripletHardness/Challenge.lean'
SOLUTION = ROOT / 'palomar/TripletHardness/Solution.lean'
CONFIG = ROOT / 'palomar/TripletHardness/comparator.json'
BEGIN = '-- BEGIN SHARED DEFINITIONS\n'
END = '-- END SHARED DEFINITIONS\n'


def shared(text):
    assert text.count(BEGIN) == text.count(END) == 1
    start = text.index(BEGIN)
    stop = text.index(END)+len(END)
    return start,stop,text[start:stop]


def signature(text,name):
    match = re.search(r'(?m)^(?:theorem|lemma) '+re.escape(name)+r'\b',text)
    assert match, name
    text = text[match.start():]
    return ' '.join(text[:text.index(':= by')].split())


def main():
    assert all(arg == '--check' for arg in sys.argv[1:]), 'only --check is supported'
    _,_,definition_block = shared(DEFS.read_text())
    challenge = CHALLENGE.read_text()
    start,stop,challenge_block = shared(challenge)
    if '--check' in sys.argv:
        assert definition_block == challenge_block, 'Challenge definitions drifted'
    else:
        challenge = challenge[:start]+definition_block+challenge[stop:]
        CHALLENGE.write_text(challenge)
    solution = SOLUTION.read_text()
    library = '\n'.join(p.read_text() for p in sorted((ROOT/'TripletHardness').glob('*.lean')))
    targets = json.loads(CONFIG.read_text())['theorem_names']
    for qualified in targets:
        name = qualified.rsplit('.',1)[1]
        assert signature(challenge,name) == signature(solution,name), name
        assert signature(challenge,name) == signature(library,name), name
    assert not re.search(r'(?m)^import TripletHardness\.',challenge)
    for name,text in [('library',library),('Solution',solution)]:
        uncommented = re.sub(r'/\-.*?\-/','',text,flags=re.S)
        uncommented = re.sub(r'--[^\n]*','',uncommented)
        assert not re.search(r'\b(sorry|admit|axiom)\b',uncommented), name
    print(f'PASS: exact shared definitions, {len(targets)} matching target signatures, '
          'no proof placeholders or introduced axioms in library/Solution. Lean was not run.')


if __name__ == '__main__':
    main()
