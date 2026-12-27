#!/usr/bin/env python3
import json,pathlib,re,subprocess,sys
import yaml,jsonschema
ROOT=pathlib.Path(__file__).resolve().parents[1]
subprocess.run([sys.executable,str(ROOT/'lean/scripts/sync_submission.py'),'--check'],check=True)
meta=yaml.safe_load((ROOT/'lean/palomar/ProjectiveCollapse/formalization.yaml').read_text())
schema=json.loads((ROOT/'checks/formalization-v0.4.schema.json').read_text())
jsonschema.Draft7Validator(schema).validate(meta)
files=list((ROOT/'lean/ProjectiveCollapse').glob('*.lean'))+[ROOT/'lean/palomar/ProjectiveCollapse/Solution.lean']
for p in files:
    text=p.read_text()
    assert not re.search(r'\b(sorry|admit|axiom)\b',text),str(p)
comp=json.loads((ROOT/'lean/palomar/ProjectiveCollapse/comparator.json').read_text())
challenge=(ROOT/'lean/palomar/ProjectiveCollapse/Challenge.lean').read_text()
assert len(re.findall(r'\bsorry\b',challenge))==len(comp['theorem_names'])
assert not re.search(r'^import (ProjectiveCollapse|.*Solution|.*Main|.*Bounds)',challenge,re.M)
manifest=json.loads((ROOT/'lean/lake-manifest.json').read_text())
assert next(p for p in manifest['packages'] if p['name']=='mathlib')['rev']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
assert (ROOT/'docs/paper.pdf').is_file()
assert json.loads((ROOT/'checks/results.json').read_text())['finite_ranked_histories']==18
carrier=json.loads((ROOT/'checks/carrier_results.json').read_text())
assert sum(x['histories'] for x in carrier['background_cases'])==4860
print(json.dumps({'targets':len(comp['theorem_names']),'metadata':'valid v0.4','solution_admissions':0,'scope':'metadata and source alignment'}))
