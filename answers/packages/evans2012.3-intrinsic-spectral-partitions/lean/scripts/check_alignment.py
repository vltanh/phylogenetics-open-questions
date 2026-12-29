#!/usr/bin/env python3
"""Static alignment checks only: no Lean elaboration or kernel verification."""
from pathlib import Path
import json,re
root=Path(__file__).resolve().parents[1]
ns='SpectralPartitions'
lib=root/ns
out=root/'palomar'/ns

def headers(text):
    result={}
    for m in re.finditer(r'^(?:theorem|lemma)\s+(\w+)\b',text,re.M):
        end=text.index(':= by',m.end())
        result[m.group(1)]=' '.join(text[m.start():end].split())
    return result

src={}
for file in sorted(lib.glob('*.lean')):
    text=file.read_text()
    assert not re.search(r'\b(?:sorry|admit|sorryAx)\b',text),file
    assert not re.search(r'^\s*(?:axiom|constant)\s',text,re.M),file
    src.update(headers(text))
challenge=(out/'Challenge.lean').read_text()
solution=(out/'Solution.lean').read_text()
assert not re.search(r'\b(?:sorry|admit|sorryAx)\b',solution)
assert headers(challenge)==src==headers(solution)
expected=(lib/'Defs.lean').read_text().strip()
actual=challenge.split('-- BEGIN COPIED DEFINITIONS\n')[1].split('-- END COPIED DEFINITIONS')[0].strip()
assert actual==expected,'Challenge definitions differ from library'
assert re.findall(r'^import\s+(.+)$',challenge,re.M)==['Mathlib']
config=json.loads((out/'comparator.json').read_text())
assert config['definition_names'] == []
fixed = re.findall(r'^(?:noncomputable )?(?:def|abbrev)\s+(\w+)\b', expected, re.M)
assert fixed and len(fixed) == len(set(fixed))
assert re.findall(r'^(?:noncomputable )?(?:def|abbrev)\s+(\w+)\b', challenge, re.M) == fixed
assert set(config['theorem_names'])=={'SpectralPartitionsChallenge.'+n for n in src}
assert challenge.count('  sorry')==len(src)
audit=(root/'scripts'/'Audit.lean').read_text()
imports=set(re.findall(r'^import all (.+)$',audit,re.M))
expected_imports={'SpectralPartitions.'+f.stem for f in lib.glob('*.lean')}|{'SpectralPartitions.Solution'}
assert imports==expected_imports,(imports,expected_imports)
print('Static signature, definition and admission checks passed.')
