#!/usr/bin/env python3
"""Static source/metadata checks only. Does not invoke Lean."""
from pathlib import Path
import json,re
import yaml,jsonschema
R=Path(__file__).resolve().parents[1]
L=R/'lean'
files={p.name:p.read_text() for p in [L/'PsarWeights/Defs.lean',L/'PsarWeights/Main.lean',L/'palomar/PsarWeights/Challenge.lean',L/'palomar/PsarWeights/Solution.lean']}
for name in ('Defs.lean','Main.lean','Solution.lean'):
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',files[name]),name
    assert 'skipKernelTC' not in files[name],name
assert files['Challenge.lean'].splitlines()[0]=='import Mathlib'
assert files['Solution.lean'].splitlines()[0]=='import Mathlib'

def headers(text):
    result={}
    for m in re.finditer(r'^theorem (\w+)',text,re.M):
        end=text.index(' := by',m.start())
        result[m.group(1)]=text[m.start():end]
    return result
h=headers(files['Main.lean']);hc=headers(files['Challenge.lean']);hs=headers(files['Solution.lean'])
assert h==hc==hs
assert len(h)==15
assert len(re.findall(r'\bsorry\b',files['Challenge.lean']))==15
ns='namespace PsarWeights\nnoncomputable section\n'
end='\nend\nend PsarWeights\n'
defbody=files['Defs.lean'].split(ns,1)[1].rsplit(end,1)[0]
proofbody=files['Main.lean'].split(ns,1)[1].rsplit(end,1)[0]
assert defbody in files['Challenge.lean'] and defbody in files['Solution.lean']
assert proofbody in files['Solution.lean']
conf=json.loads((L/'palomar/PsarWeights/comparator.json').read_text())
assert conf['theorem_names']==['PsarWeightsChallenge.'+n for n in h]
manifest=json.loads((L/'lake-manifest.json').read_text())
mathlib=next(p for p in manifest['packages'] if p['name']=='mathlib')
assert mathlib['rev']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
assert (L/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.0-rc1'
meta=yaml.safe_load((L/'palomar/PsarWeights/formalization.yaml').read_text())
schema=json.loads((R/'checks/schema/v0.4.schema.json').read_text())
jsonschema.Draft7Validator(schema).validate(meta)
assert [x['lean'] for x in meta['alignment']['statements']]==conf['theorem_names']
print(json.dumps({'targets':15,'definition_correspondence':True,'proof_source_replay':True,
                  'metadata':'official v0.4 schema passed','solution_admissions':0,
                  'lean_compilation':'not run'},indent=2))
