#!/usr/bin/env python3
"""Check fixed context, target signatures, holes and official metadata; does not run Lean."""
import json
from pathlib import Path
import subprocess
import sys
import yaml
import jsonschema
r=Path(__file__).resolve().parents[1]
subprocess.run([sys.executable,str(r/'lean/scripts/sync_challenge.py'),'--check'],check=True)
schema=r/'checks/formalization-v0.4.schema.json'
jsonschema.validate(yaml.safe_load((r/'lean/palomar/EdgeSpread/formalization.yaml').read_text()),json.loads(schema.read_text()))
proof=json.loads((r/'checks/kernel-verification.json').read_text())
assert proof['status']=='passed' and proof['original_targets']==15
assert proof['nanoda']==proof['lean_default']=='accepted'
print('Source alignment and official v0.4 schema passed; actual kernel evidence recorded separately.')
