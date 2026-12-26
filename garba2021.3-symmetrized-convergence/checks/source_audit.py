#!/usr/bin/env python3
"""Static checks only. Does not compile Lean or inspect kernel axiom dependencies."""
from pathlib import Path
import json
import re
import subprocess

root=Path(__file__).resolve().parents[1]
subprocess.run(['python3',str(root/'lean/scripts/sync_targets.py'),'--check'],check=True)
for p in (root/'lean').rglob('*.lean'):
    text=p.read_text()
    # Remove comments before scanning actual ordinary source.
    text=re.sub(r'/\-[\s\S]*?\-/','',text)
    text=re.sub(r'--[^\n]*','',text)
    assert not re.search(r'\baxiom\b|\badmit\b|\bunsafe\b|\bimplemented_by\b',text),p
    if p.name!='Challenge.lean':
        assert not re.search(r'\bsorry\b',text),p
manifest=json.loads((root/'lean/lake-manifest.json').read_text())
mathlib=next(p for p in manifest['packages'] if p['name']=='mathlib')
assert mathlib['rev']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
assert (root/'lean/lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.0-rc1'
print('Source checks passed; Lean/Comparator/NanoDa were not executed.')
