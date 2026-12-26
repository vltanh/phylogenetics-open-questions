#!/usr/bin/env python3
"""Check literal Palomar source alignment and metadata. Does NOT compile Lean."""
import importlib.util,json,re,subprocess,sys
from pathlib import Path
import yaml
R=Path(__file__).resolve().parents[1]
subprocess.run([sys.executable,str(R/'checks/generate_palomar.py'),'--check'],check=True)
meta=yaml.safe_load((R/'lean/palomar/SplitHexagon/formalization.yaml').read_text())
config=json.loads((R/'lean/palomar/SplitHexagon/comparator.json').read_text())
assert meta['version']=='v0.4'
ids=set(config['theorem_names'])
assert ids==set(t['lean'] for t in meta['alignment']['statements'])
assert len(ids)==27
assert meta['status']['sorry_count']==0
for path in [R/'lean/SplitHexagon/Defs.lean',R/'lean/SplitHexagon/Main.lean',R/'lean/palomar/SplitHexagon/Solution.lean']:
 text=path.read_text()
 text=re.sub(r'/\-.*?\-/','',text,flags=re.S)
 text=re.sub(r'--[^\n]*','',text)
 assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',text),path
challenge=(R/'lean/palomar/SplitHexagon/Challenge.lean').read_text()
assert len(re.findall(r'\bsorry\b',challenge))==len(ids)
assert 'import Mathlib'==challenge.splitlines()[0]
assert 'v4.37.0-rc1' in (R/'lean/lean-toolchain').read_text()
print(f'PASS: {len(ids)} literal Palomar targets, v0.4 YAML, checked pin, no source proof admissions.')
