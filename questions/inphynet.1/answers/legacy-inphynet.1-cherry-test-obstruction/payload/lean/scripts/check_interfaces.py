#!/usr/bin/env python3
"""Static definition/header alignment; this does not invoke the Lean kernel."""
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parent.parent
P = ROOT / 'palomar/CherryTests'
defs = (ROOT / 'CherryTests/Defs.lean').read_text()
challenge = (P / 'Challenge.lean').read_text()
solution = (P / 'Solution.lean').read_text()
config = json.loads((P / 'comparator.json').read_text())
begin, end = '-- BEGIN SHARED DEFINITIONS\n', '-- END SHARED DEFINITIONS\n'


def block(s):
    assert s.count(begin) == s.count(end) == 1
    return s[s.index(begin):s.index(end) + len(end)]


assert block(defs) == block(challenge), 'shared definitions differ'
assert re.findall(r'^import (.+)$', challenge, re.M) == ['Mathlib']
for target in config['theorem_names']:
    name = target.split('.')[-1]
    pattern = r'(?m)^theorem ' + re.escape(name) + r'\b'
    def header(s):
        m = re.search(pattern, s)
        assert m, (target, 'missing')
        return s[m.start():s.index(' := by', m.start())]
    core = '\n'.join(p.read_text() for p in (ROOT / 'CherryTests').glob('*.lean'))
    assert header(challenge) == header(solution) == header(core), (target, 'header mismatch')
for p in [*sorted((ROOT / 'CherryTests').glob('*.lean')), P / 'Solution.lean']:
    text = re.sub(r'/\-.*?\-/', '', p.read_text(), flags=re.S)
    text = re.sub(r'--.*', '', text)
    assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b', text), p
assert len(re.findall(r'\bsorry\b', challenge)) == len(config['theorem_names'])
assert 'v4.37.0-rc1' in (ROOT / 'lean-toolchain').read_text()
manifest = json.loads((ROOT / 'lake-manifest.json').read_text())
mathlib = next(x for x in manifest['packages'] if x['name'] == 'mathlib')
assert mathlib['rev'] == '31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
print(f'PASS: shared definitions, {len(config["theorem_names"])} identical target headers, '
      'no proof admissions/custom axioms, exact dependency pin; Lean compilation pending.')
