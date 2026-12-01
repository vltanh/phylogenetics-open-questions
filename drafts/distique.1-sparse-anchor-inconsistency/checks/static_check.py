#!/usr/bin/env python3
"""Static packaging checks; explicitly not a Lean elaborator or kernel check."""
from pathlib import Path
import re,subprocess,sys,json,argparse
ROOT=Path(__file__).resolve().parents[1]
p=argparse.ArgumentParser();p.add_argument('--schema');a=p.parse_args()
subprocess.run([sys.executable,str(ROOT/'lean/scripts/sync_challenge.py'),'--check'],check=True)
def strip_comments(s):
    # Nested Lean block comments plus line comments; strings do not hold proof code here.
    while True:
        t=re.sub(r'/-(?:(?!/-|-/)[\s\S])*-/','',s)
        if t==s:break
        s=t
    return re.sub(r'--[^\n]*','',s)
files=[p for p in (ROOT/'lean').rglob('*.lean') if '.lake' not in p.relative_to(ROOT).parts]
for path in files:
    if path.name=='Challenge.lean':continue
    s=strip_comments(path.read_text())
    assert not re.search(r'\b(sorry|admit|axiom)\b',s),f'Proof placeholder or axiom: {path}'
config=json.loads((ROOT/'lean/palomar/Distique/comparator.json').read_text())
assert len(config['theorem_names'])==23
manifest=json.loads((ROOT/'lean/lake-manifest.json').read_text())
assert manifest['name']=='Distique'
assert next(x for x in manifest['packages'] if x['name']=='mathlib')['rev']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
assert (ROOT/'lean/lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.0-rc1'
assert (ROOT/'docs/paper.pdf').read_bytes().startswith(b'%PDF')
if a.schema:
    import yaml,jsonschema
    metadata=yaml.safe_load((ROOT/'lean/palomar/Distique/formalization.yaml').read_text())
    jsonschema.validate(metadata,json.loads(Path(a.schema).read_text()))
    print('Official metadata schema: passed')
print(json.dumps({'targets':23,'proof_modules':len(files)-1,'proof_placeholder_scan':'passed','dependency_pins':'passed'}))
