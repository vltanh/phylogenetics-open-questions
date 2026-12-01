#!/usr/bin/env python3
"""Static target/definition fidelity checks, explicitly not Lean elaboration."""
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PKG = ROOT / 'palomar/EqualInputContractions'
TARGETS = json.loads((ROOT / 'scripts/targets.json').read_text())


def statement(text, name):
    hit = re.search(r'\btheorem\s+' + re.escape(name) + r'\b', text)
    assert hit, name
    return text[hit.start():].split(':=', 1)[0].strip()


def shared(text):
    return text.split('-- BEGIN SHARED DEFINITIONS\n', 1)[1].split('-- END SHARED DEFINITIONS', 1)[0]


def main():
    challenge = (PKG / 'Challenge.lean').read_text()
    solution = (PKG / 'Solution.lean').read_text()
    defs = (ROOT / 'EqualInputContractions/Defs.lean').read_text()
    assert shared(defs) == shared(challenge)
    assert not re.search(r'\b(theorem|lemma|axiom|sorry|admit)\b', shared(defs))
    assert challenge.startswith('import Mathlib\n')
    assert len(re.findall(r'\bsorry\b', challenge)) == len(TARGETS)
    for source in list((ROOT / 'EqualInputContractions').glob('*.lean')) + [PKG / 'Solution.lean']:
        text = source.read_text()
        assert not re.search(r'\b(sorry|admit|axiom|unsafe)\b', text), source
    for t in TARGETS:
        source = (ROOT / ('EqualInputContractions/' + t['module'] + '.lean')).read_text()
        expected = statement(source, t['name'])
        assert expected == statement(challenge, t['name']), t['name']
        assert expected == statement(solution, t['name']), t['name']
    config = json.loads((PKG / 'comparator.json').read_text())
    assert config['theorem_names'] == ['EqualInputContractionsChallenge.' + t['name'] for t in TARGETS]
    print(f'PASS: {len(TARGETS)} exact targets, independent canonical definitions, no library/Solution admissions.')
    print('NOT RUN: Lean elaboration, compilation, kernel checking, Comparator, NanoDa.')


if __name__ == '__main__':
    main()
