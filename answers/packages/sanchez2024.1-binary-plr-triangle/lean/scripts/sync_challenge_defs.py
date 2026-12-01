#!/usr/bin/env python3
"""Audit the definition-only Challenge import boundary and exact statements."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent.parent
MODEL = {'Defs', 'WitnessDefs', 'Weights', 'RealDefs'}


def statement(text, name):
    pattern = r'(?m)^theorem ' + re.escape(name) + r'\b'
    start = re.search(pattern, text).start()
    end = text.index(':= by', start)
    return re.sub(r'\s+', ' ', text[start:end]).strip()


def main():
    for module in MODEL:
        source = (ROOT / 'BinaryPLR' / (module + '.lean')).read_text()
        assert not re.search(r'^\s*(theorem|lemma|axiom)\b', source, re.M), module
        assert not re.search(r'\bsorry\b', source), module
        for target in re.findall(r'^public import BinaryPLR\.(\w+)', source, re.M):
            assert target in MODEL, (module, target)
    challenge = (ROOT / 'palomar/BinaryPLR/Challenge.lean').read_text()
    solution = (ROOT / 'palomar/BinaryPLR/Solution.lean').read_text()
    imports = re.findall(r'^public import (.*)$', challenge, re.M)
    assert imports == ['BinaryPLR.RealDefs'], imports
    names = re.findall(r'^theorem (\w+)', challenge, re.M)
    assert len(names) == 8, names
    for name in names:
        assert statement(challenge, name) == statement(solution, name), name
    assert len(re.findall(r'\bsorry\b', challenge)) == len(names)
    print('Challenge imports only canonical model definitions; all eight statements match Solution.')


if __name__ == '__main__':
    main()
