#!/usr/bin/env python3
"""Static fidelity/admission/schema checks; explicitly not Lean verification."""
from pathlib import Path
import importlib.util
import json
import re
import subprocess
import sys
import yaml
import jsonschema
ROOT=Path(__file__).resolve().parents[1]
subprocess.run([sys.executable,str(ROOT/'lean/scripts/sync_challenge.py'),'--check'],check=True)
files=[ROOT/'lean/PositiveSplitRecovery/Defs.lean',ROOT/'lean/PositiveSplitRecovery/Main.lean',ROOT/'lean/palomar/PositiveSplitRecovery/Solution.lean']
for file in files:
    text=file.read_text()
    text=re.sub(r'/\-.*?\-/','',text,flags=re.S)
    text=re.sub(r'--[^\n]*','',text)
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',text),file
challenge=(ROOT/'lean/palomar/PositiveSplitRecovery/Challenge.lean').read_text()
assert challenge.startswith('import Mathlib\n')
assert 'import PositiveSplitRecovery' not in challenge
assert len(re.findall(r'\bsorry\b',challenge))==22
config=json.loads((ROOT/'lean/palomar/PositiveSplitRecovery/comparator.json').read_text())
assert len(config['theorem_names'])==22
assert set(config['permitted_axioms'])=={'propext','Quot.sound','Classical.choice'}
assert config['enable_nanoda'] is True
manifest=json.loads((ROOT/'lean/lake-manifest.json').read_text())
mathlib=[p for p in manifest['packages'] if p['name']=='mathlib'][0]
assert mathlib['rev']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
assert (ROOT/'lean/lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.0-rc1'
meta=yaml.safe_load((ROOT/'lean/palomar/PositiveSplitRecovery/formalization.yaml').read_text())
jsonschema.validate(meta,json.loads((ROOT/'checks/formalization-v0.4.schema.json').read_text()))
assert len(meta['alignment']['statements'])==22
print('Static checks passed: independent definitions, 22 signatures, admissions, pins, official v0.4 metadata.')
print('Not run: Lean compilation, kernel, transitive axiom audit, Comparator or NanoDa.')
