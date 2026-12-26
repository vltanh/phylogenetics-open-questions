#!/usr/bin/env python3
"""Source alignment and official metadata validation."""
from pathlib import Path
import importlib.util
import json,re,subprocess,sys
import yaml,jsonschema
root=Path(__file__).resolve().parents[1]
subprocess.run([sys.executable,str(root/'lean/scripts/sync_palomar.py'),'--check'],check=True)
spec=importlib.util.spec_from_file_location('sync',root/'lean/scripts/sync_palomar.py')
mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
meta=yaml.safe_load((root/'lean/palomar/FiveCycle/formalization.yaml').read_text())
jsonschema.validate(meta,json.loads((root/'checks/formalization-v0.4.schema.json').read_text()))
assert {x['lean'].split('.')[-1] for x in meta['alignment']['statements']}==set(mod.TARGETS)
proofs=list((root/'lean/FiveCycle').glob('*.lean'))+[root/'lean/palomar/FiveCycle/Solution.lean']
for p in proofs:
 text=p.read_text()
 text=re.sub(r'/\-[\s\S]*?\-/','',text)
 text=re.sub(r'--[^\n]*','',text)
 assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',text),p
challenge=(root/'lean/palomar/FiveCycle/Challenge.lean').read_text()
assert len(re.findall(r'^  sorry$',challenge,re.M))==len(mod.TARGETS)
assert 'import FiveCycle' not in challenge
for module in ("SixCycle","GeneralCycle"):
    base=root/"lean"/"palomar"/module
    subprocess.run([sys.executable, str(root/"lean"/"scripts"/("check_"+module[:-5].lower()+"_extension.py"))],check=True)
    meta=yaml.safe_load((base/"formalization.yaml").read_text())
    jsonschema.validate(meta,json.loads((root/"checks/formalization-v0.4.schema.json").read_text()))
print("Challenge signatures, proof sources, comparator targets and metadata passed.")
