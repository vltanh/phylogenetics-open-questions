#!/usr/bin/env python3
"""Static source checks only; this does not elaborate or kernel-check Lean."""
from pathlib import Path
import json
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
subprocess.run([sys.executable, str(ROOT / 'lean/scripts/prepare_palomar.py'), '--check'], check=True)
checked = []
for path in sorted((ROOT / 'lean').rglob('*.lean')):
    if path.name == 'Challenge.lean':
        continue
    source = path.read_text()
    source = re.sub(r'/-.*?-/', '', source, flags=re.S)
    source = re.sub(r'--[^\n]*', '', source)
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b', source), path
    checked.append(str(path.relative_to(ROOT)))
manifest = json.loads((ROOT / 'lean/lake-manifest.json').read_text())
mathlib = next(p for p in manifest['packages'] if p['name'] == 'mathlib')
assert mathlib['rev'] == '31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
print(json.dumps({'source_modules_checked': checked,
                  'proof_holes_outside_challenge': 0,
                  'formal_status': 'Static checks passed; pinned build and kernel evidence recorded in checks/build-repair-verification.json'}, indent=2))
