"""Source, metadata, dependency pin and formal-boundary checks."""
from pathlib import Path
import importlib.util,json,subprocess,sys
import jsonschema,yaml
ROOT=Path(__file__).resolve().parents[1]
subprocess.run([sys.executable,str(ROOT/'lean/scripts/sync_interfaces.py'),'--check'],check=True)
meta=yaml.safe_load((ROOT/'lean/palomar/Unrooted/formalization.yaml').read_text())
schema=json.loads((ROOT/'checks/formalization-v0.4.schema.json').read_text())
jsonschema.validate(meta,schema)
assert (ROOT/'lean/lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.0-rc1'
assert 'rev = "v4.37.0-rc1"' in (ROOT/'lean/lakefile.toml').read_text()
manifest=json.loads((ROOT/'lean/lake-manifest.json').read_text())
assert any(p['name']=='mathlib' and p['inputRev']=='v4.37.0-rc1' for p in manifest['packages'])
config=json.loads((ROOT/'lean/palomar/Unrooted/comparator.json').read_text())
assert config['definition_names'] == []
assert config['theorem_names'] == [row['lean'] for row in meta['alignment']['statements']]
assert set(meta['status']['axioms']) == set(config['permitted_axioms'])
assert len(set(config['theorem_names'])) == len(config['theorem_names'])
assert all(s['status']=='lean-verified' for s in meta['alignment']['statements'])
assert 'Comparator' in meta['review']['notes']
print('v0.4 schema, dependency pins, target metadata and formal-status checks passed.')
