"""Source, metadata, dependency pin and formal-boundary checks (not a Lean compiler)."""
from pathlib import Path
import importlib.util,json,subprocess,sys
import jsonschema,yaml
ROOT=Path(__file__).resolve().parents[1]
subprocess.run([sys.executable,str(ROOT/'lean/scripts/sync_interfaces.py'),'--check'],check=True)
meta=yaml.safe_load((ROOT/'lean/palomar/Pauplin/formalization.yaml').read_text())
schema=json.loads((ROOT/'checks/formalization-v0.4.schema.json').read_text())
jsonschema.validate(meta,schema)
assert (ROOT/'lean/lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.0-rc1'
assert 'rev = "v4.37.0-rc1"' in (ROOT/'lean/lakefile.toml').read_text()
manifest=json.loads((ROOT/'lean/lake-manifest.json').read_text())
assert any(p['name']=='mathlib' and p['inputRev']=='v4.37.0-rc1' for p in manifest['packages'])
config=json.loads((ROOT/'lean/palomar/Pauplin/comparator.json').read_text())
assert len(config['theorem_names'])==32 and config['definition_names']==[]
assert len(meta['alignment']['statements'])==32
assert all(s['status']=='kernel-checked' for s in meta['alignment']['statements'])
assert 'both Comparator kernels pass' in meta['project']['description']
record=json.loads((ROOT/'checks/verification.json').read_text())
assert record['original_target_axiom_audits']==32 and record['comparator']['copied_fixed_definitions']==17
assert record['comparator']['lean_kernel']==record['comparator']['nanoda_kernel']=='accepted'
print('v0.4 schema, dependency pins, 32-target metadata and recorded verification checks passed; this static check does not rerun Lean.')
