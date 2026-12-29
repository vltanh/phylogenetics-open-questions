#!/usr/bin/env python3
"""Static source checks only: deliberately never calls Lean or Comparator."""
from pathlib import Path
import hashlib
import json
import re
import sys

root = Path(__file__).resolve().parents[1]
lean = root/'lean'
ns = 'ScoreDistribution'
palomar = lean/'palomar'/ns
texts = {p:p.read_text() for p in lean.rglob('*.lean') if '.lake' not in p.parts}
def uncomment(s):
    s = re.sub(r'/\-[\s\S]*?\-/', '', s)
    return re.sub(r'--[^\n]*','',s)

def signatures(s):
    return {m.group(1):re.sub(r'\s+',' ',m.group(0))
            for m in re.finditer(r'\btheorem\s+(\w+)\b[\s\S]*? := by',uncomment(s))}

def shared(s):
    return s.split('-- BEGIN SHARED DEFINITIONS\n',1)[1].split('-- END SHARED DEFINITIONS',1)[0]

challenge=texts[palomar/'Challenge.lean']
solution=texts[palomar/'Solution.lean']
assert shared(challenge)==shared(texts[lean/ns/'Defs.lean'])
assert 'import ScoreDistribution' not in challenge
assert not re.search(r'\b(theorem|lemma|axiom|sorry|admit)\b',uncomment(shared(challenge)))
cs,ss=signatures(challenge),signatures(solution)
assert cs==ss, 'Challenge/Solution signatures differ'
config=json.loads((palomar/'comparator.json').read_text())
assert sorted(config['theorem_names'])==sorted(f'{ns}Challenge.{n}' for n in cs)
source_sigs={}
for p,s in texts.items():
    if 'palomar' not in p.parts:
        source_sigs.update(signatures(s))
for name,sig in cs.items():
    assert source_sigs[name]==sig, name
    assert f'exact {ns}.{name} ' in solution, name
for p,s in texts.items():
    if p.name=='Challenge.lean':
        assert len(re.findall(r'\bsorry\b',uncomment(s)))==len(cs)
    else:
        assert not re.search(r'\b(sorry|admit|axiom|unsafe)\b',uncomment(s)),str(p)
for term in ['lcaDup','lcaLoss','lca_depth','specs_lca','duplication_bridge','loss_bridge','score_lca']:
    assert term in texts[lean/ns/'Bridge.lean']
assert 'forest_distribution' in cs
report={'status':'passed','verification_kind':'static source review; not Lean elaboration',
        'challenge_targets':len(cs),'source_theorems':len(source_sigs),
        'challenge_solution_signatures':'exact','copied_definitions':'byte-identical',
        'solution_proof_admissions':0,'lean_compiled':False,'kernel_checked':False,
        'comparator_run':False,'nanoda_run':False,
        'definitions_sha256':hashlib.sha256(shared(challenge).encode()).hexdigest()}
try:
    import yaml,jsonschema
    meta=yaml.safe_load((palomar/'formalization.yaml').read_text())
    schema_path=root/'checks'/'formalization-v0.4.schema.json'
    jsonschema.validate(meta,json.loads(schema_path.read_text()))
    report['metadata_schema']='bundled official v0.4: passed'
    report['metadata_schema_sha256']=hashlib.sha256(schema_path.read_bytes()).hexdigest()
except ImportError:
    report['metadata_schema']='Python yaml/jsonschema unavailable; not validated'
(root/'checks'/'static_audit.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
