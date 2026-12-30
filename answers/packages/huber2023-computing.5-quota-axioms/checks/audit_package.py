"""Check the metadata, statement map, declaration audit and pinned dependencies."""

import json
from pathlib import Path
import re
import subprocess
import sys

import jsonschema
import yaml


ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / 'lean'
PAL = LEAN / 'palomar/QuotaConsensus'


def read(path):
    return json.loads(path.read_text())


def run(path, *args):
    subprocess.run([sys.executable, '-B', str(path), *args], check=True)


run(LEAN / 'scripts/sync_targets.py', '--check')
data = yaml.safe_load((PAL / 'formalization.yaml').read_text())
jsonschema.validate(data, read(ROOT / 'checks/formalization-v0.4.schema.json'))
project = read(ROOT / 'PALOMAR_SUBMISSION.json')
config = read(PAL / 'comparator.json')
names = config['theorem_names']
assert data['status']['sorry_count'] == data['status']['sorry_in_definitions'] == 0
assert sorted(data['status']['axioms']) == sorted(config['permitted_axioms'])
assert len(names) == len(set(names))
assert project['result_status'] == data['status']['result_status']
for key in ('challenge', 'solution', 'comparator', 'metadata'):
    assert (LEAN / project[key]).is_file()
assert (ROOT / 'docs/paper.pdf').read_bytes().startswith(b'%PDF-')

manifest = read(LEAN / 'lake-manifest.json')
pins = {d['name']: d['rev'] for d in manifest['packages']}
assert all(re.fullmatch(r'[a-f0-9]{40}', rev) for rev in pins.values())
assert all(d['url'].startswith('https://github.com/') for d in manifest['packages'])
assert f'rev = "{pins["mathlib"]}"' in (LEAN / 'lakefile.toml').read_text()
assert manifest['name'] == 'QuotaConsensus'

challenge = (PAL / 'Challenge.lean').read_text()
solution = (PAL / 'Solution.lean').read_text()
assert challenge.count('  sorry\n') == len(names)
assert 'public import QuotaConsensus\n' in solution
assert not re.search(r'^public import QuotaConsensus$', challenge, re.M)
headers = r'^theorem\s+.*? := by'
assert re.findall(headers, challenge, re.M | re.S) == re.findall(headers, solution, re.M | re.S)

audit = (LEAN / 'scripts/Audit.lean').read_text()
files = [p for p in LEAN.rglob('*.lean') if '.lake' not in p.parts
         and p != PAL / 'Challenge.lean' and p != LEAN / 'scripts/Audit.lean']
modules = set()
for path in files:
    code = path.read_text()
    assert code.startswith('module\n')
    assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b', code), path
    modules.add('.'.join(path.relative_to(LEAN).with_suffix('').parts).removeprefix('palomar.'))
assert modules == set(re.findall(r'^import all ([\w.]+)$', audit, re.M))
assert modules == set(re.findall(r'\x60([\w.]+)', audit.split('let included :')[1].splitlines()[0]))
assert names == re.findall(r'\x60([\w.]+)', audit.split('let required :')[1].splitlines()[0])

targets = read(LEAN / 'scripts/targets.json')
paper = (ROOT / 'docs/paper.tex').read_text()
labels = re.findall(r'\\begin\{(theorem|lemma|corollary)\}(?:\[.*?\])?\\label\{([^}]+)\}', paper)
keys = {label: f'{kind.capitalize()} {i} ({label})' for i, (kind, label) in enumerate(labels, 1)}
assert set(keys) == {t['paper'] for t in targets}
proofs = re.findall(r'\("([\w:]+)", \x60\x60QuotaConsensus\.(\w+)\)', audit)
assert proofs == [(t['paper'], t['target']) for t in targets]
assert names == ['QuotaConsensusChallenge.' + t['target'] for t in targets]
assert data['alignment']['statements'] == [
    dict(source=t['paper'], lean=name, module='QuotaConsensus.Solution', status='formalized')
    for t, name in zip(targets, names)]
rows = ['manuscript\tmodule\tproof\tchallenge']
for row in sorted(targets, key=lambda t: list(keys).index(t['paper'])):
    rows.append('\t'.join((keys[row['paper']], 'QuotaConsensus.' + row['module'],
                           'QuotaConsensus.' + row['target'],
                           'QuotaConsensusChallenge.' + row['target'])))
assert (ROOT / 'docs/theorem-map.tsv').read_text().splitlines() == rows
if (LEAN / '.lake/route_deps.tsv').exists():
    run(ROOT / 'checks/check_routes.py')
print('PASS metadata, manuscript coverage, synchronized statements and dependency pins')
