#!/usr/bin/env python3
"""Static source and metadata audit; deliberately does not invoke Lean."""
from pathlib import Path
import json,re,subprocess,sys
import yaml,jsonschema
ROOT = Path(__file__).resolve().parents[1]
subprocess.run([sys.executable,str(ROOT/'lean/scripts/sync_challenge.py'),'--check'],check=True)
folder = ROOT/'lean/palomar/AnchorConsistency'
config = json.loads((folder/'comparator.json').read_text())
challenge,solution = (folder/'Challenge.lean').read_text(),(folder/'Solution.lean').read_text()
assert re.findall(r'^import (.+)$',challenge,re.M) == ['Mathlib']
assert set(config['permitted_axioms']) == {'propext','Quot.sound','Classical.choice'}
assert challenge.count('\n  sorry\n') == len(config['theorem_names']) == 34
for p in (ROOT/'lean').rglob('*.lean'):
    if p.name == 'Challenge.lean': continue
    source = re.sub(r'/\-.*?\-/','',p.read_text(),flags=re.S)
    source = re.sub(r'--[^\n]*','',source)
    assert not re.search(r'\b(sorry|admit|axiom|unsafe)\b',source),p
for theorem in config['theorem_names']:
    name = theorem.rsplit('.',1)[1]
    assert re.search(r'\btheorem '+name+r'\b',challenge)
    assert re.search(r'\btheorem '+name+r'\b',solution)
manifest = json.loads((ROOT/'lean/lake-manifest.json').read_text())
mathlib = next(p for p in manifest['packages'] if p['name']=='mathlib')
assert mathlib['rev'] == '31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
assert (ROOT/'lean/lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.37.0-rc1'
assert (ROOT/'docs/paper.pdf').read_bytes().startswith(b'%PDF-')
assert (ROOT/'docs/paper.tex').read_text().rstrip().endswith(r'\end{document}')
report = json.loads((ROOT/'checks/verification.json').read_text())
assert report['status']=='passed' and report['lean_compiled'] is False
metadata = yaml.safe_load((folder/'formalization.yaml').read_text())
jsonschema.validate(metadata,json.loads((ROOT/'checks/formalization-v0.4.schema.json').read_text()))
assert set(n for s in metadata['alignment']['statements'] for n in s['lean']) == set(config['theorem_names'])
mapping = json.loads((ROOT/'docs/paper-lean-map.json').read_text())
assert len(mapping['results'])==6
assert set(n for s in mapping['results'] for n in s['challenge']) == set(config['theorem_names'])
print(json.dumps({'status':'PASS','challenge_targets':len(config['theorem_names']),
 'independent_definitions':len(re.findall(r'^ ?(?:def|abbrev|structure|inductive) ',challenge,re.M)),
 'comparator_definition_targets':len(config['definition_names']),
 'library_source_holes':0,'metadata_schema':'v0.4','lean_compiled':False},indent=2))
