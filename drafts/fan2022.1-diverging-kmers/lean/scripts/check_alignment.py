#!/usr/bin/env python3
"""Check exact textual statement/definition fidelity, not Lean elaboration."""
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parents[1]
CONFIG = json.loads((ROOT / 'scripts/targets.json').read_text())
PKG = ROOT / 'palomar/DivergingKmers'
challenge = (PKG / 'Challenge.lean').read_text()
solution = (PKG / 'Solution.lean').read_text()


def declaration(text, kind, name):
    start = re.search(r'^' + kind + ' ' + re.escape(name) + r'\b', text, re.M).start()
    end = text.find('\n\n', start)
    return text[start:end if end >= 0 else len(text)].strip()


def signature(text, name):
    start = text.index('theorem ' + name + ' ')
    return text[start:text.index(':= by', start)]


def without_comments(text):
    text = re.sub(r'/-.*?-/', '', text, flags=re.S)
    return re.sub(r'--[^\n]*', '', text)


def shared(name):
    return challenge.split('-- BEGIN SHARED ' + name + '\n', 1)[1].split(
        '\n-- END SHARED ' + name, 1)[0].strip()


core = (ROOT / 'DivergingKmers/Defs.lean').read_text()
core = core[core.index('namespace DivergingKmers'):].strip()
assert shared('DEFINITIONS') == core, 'Core definitions drifted'
for filename, kind, name in CONFIG['core']:
    source = (ROOT / 'DivergingKmers' / filename).read_text()
    assert shared(name) == declaration(source, kind, name), name + ': shared declaration drift'
assert re.findall(r'^import (.+)$', challenge, re.M) == ['Mathlib']
assert 'import DivergingKmers.Challenge' not in solution
for filename, name, _, _ in CONFIG['targets']:
    source = (ROOT / 'DivergingKmers' / filename).read_text()
    expected = signature(source, name)
    assert signature(challenge, name) == expected, name + ': Challenge statement drift'
    assert signature(solution, name) == expected, name + ': Solution statement drift'

for path in list((ROOT / 'DivergingKmers').glob('*.lean')) + [PKG / 'Solution.lean']:
    text = without_comments(path.read_text())
    assert not re.search(r'\b(sorry|admit|sorryAx|native_decide|unsafe)\b', text), path
    assert not re.search(r'^\s*(axiom|constant|opaque)\b', text, re.M), path
assert len(re.findall(r'\bsorry\b', without_comments(challenge))) == len(CONFIG['targets'])
actual_names = ['DivergingKmersChallenge.' + item[1] for item in CONFIG['targets']]
assert json.loads((PKG / 'comparator.json').read_text())['theorem_names'] == actual_names
print(f'PASS: exact core and {len(CONFIG["core"])} extra shared declarations; '
      f'{len(actual_names)} identical target signatures; independent Challenge; source hygiene')
print('NOT RUN: Lean compilation, runtime axiom audit, Palomar comparator, NanoDa')
