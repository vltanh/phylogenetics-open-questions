"""Verify the source fingerprints, coverage of the declaration audit and metadata."""

from pathlib import Path
import hashlib
import json
import re
import runpy

import jsonschema
import yaml


root = Path(__file__).resolve().parents[1]
lean = root / 'lean'
pal = lean / 'palomar/NelpRecognition'
runpy.run_path(str(lean / 'scripts/verify_sources.py'), run_name='__main__')
files = [p for p in lean.rglob('*') if p.is_file() and '.lake' not in p.parts
         and p.suffix in ('.lean', '.toml', '.json', '')]
fidelity = json.loads((root / 'checks/signature-fidelity.json').read_text())
assert fidelity['verified_lean_sha256'] == {
    p.relative_to(root).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest() for p in files
}
schema = root / 'checks/formalization-v0.4.schema.json'
metadata = yaml.safe_load((pal / 'formalization.yaml').read_text())
jsonschema.validate(metadata, json.loads(schema.read_text()))
config = json.loads((pal / 'comparator.json').read_text())
assert metadata['status']['axioms'] == config['permitted_axioms']
assert [item['lean'] for item in metadata['alignment']['statements']] == config['theorem_names']
assert set(fidelity['source_targets']) <= set(config['theorem_names'])
receipt = json.loads((root / 'checks/kernel-verification.json').read_text())
assert receipt['targets'] == config['theorem_names']
both = json.loads((root / 'checks/integration-evidence/comparator-both.json').read_text())
assert set(both.pop('external_kernels')) == {'con-ron', 'nanoda'}
assert dict(both, enable_nanoda=True) == config
imports = set(re.findall(r'^import all (\S+)$', (lean / 'scripts/Audit.lean').read_text(), re.M))
library = {'NelpRecognition.' + p.stem for p in (lean / 'NelpRecognition').glob('*.lean')}
assert imports == library | {'NelpRecognition', 'NelpRecognition.Solution'}
for p in files:
    if p.suffix == '.lean':
        lines = p.read_text().splitlines()
        assert lines[0] == 'module' and len(lines) < 10000, p
assert len((pal / 'Challenge.lean').read_text().splitlines()) < 1000
manifest = json.loads((lean / 'lake-manifest.json').read_text())
revision = next(x['rev'] for x in manifest['packages'] if x['name'] == 'mathlib')
assert revision == '31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
assert (lean / 'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.37.0-rc1'
result = dict(status='passed', targets=len(config['theorem_names']), invokes_lean=False,
              schema_sha256=hashlib.sha256(schema.read_bytes()).hexdigest(),
              import_all_modules=len(imports), library_revision=revision)
print(json.dumps(result, indent=2))
