#!/usr/bin/env python3
"""Static source and metadata audit. Does not invoke Lean or claim kernel checking."""
from pathlib import Path
import importlib.util
import json
import re
import sys
import yaml
import jsonschema

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT/'lean'
spec = importlib.util.spec_from_file_location('sync_submission', LEAN/'scripts'/'sync_submission.py')
sync = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sync)
for path, expected in sync.expected().items():
    assert path.read_text() == expected, f'Out-of-sync snapshot: {path}'
proofs = [LEAN/'SplitCollapse'/f'{m}.lean' for m in sync.MODULES]
solution = LEAN/'palomar'/'SplitCollapse'/'Solution.lean'
challenge = solution.with_name('Challenge.lean')
for path in proofs + [solution]:
    source = path.read_text()
    body = re.sub(r'/\-.*?\-/', '', source, flags=re.S)
    body = re.sub(r'--[^\n]*', '', body)
    assert not re.search(r'\b(?:sorry|admit|axiom|native_decide|implemented_by|unsafe)\b', body), path
for path in [challenge, solution]:
    assert re.findall(r'^import (.*)$', path.read_text(), re.M) == ['Mathlib'], path
assert challenge.read_text().count('\n  sorry\n') == len(sync.TARGETS)
manifest = json.loads((LEAN/'lake-manifest.json').read_text())
assert manifest['name'] == 'SplitCollapse'
mathlib = next(p for p in manifest['packages'] if p['name'] == 'mathlib')
pin = '31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
assert mathlib['rev'] == pin and mathlib['inputRev'] == pin
assert pin in (LEAN/'lakefile.toml').read_text()
assert (LEAN/'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.37.0-rc1'
palomar = solution.parent
metadata = yaml.safe_load((palomar/'formalization.yaml').read_text())
assert metadata['version'] == 'v0.4'
schema = json.loads((palomar/'v0.4.schema.json').read_text())
jsonschema.Draft202012Validator(schema).validate(metadata)
assert {x['lean'] for x in metadata['alignment']['statements']} == {'SplitCollapse.'+x for x in sync.TARGETS}
assert all(x['status'] == 'proof-draft-uncompiled' for x in metadata['alignment']['statements'])
report = {
    'result': 'PASS',
    'snapshot_targets': len(sync.TARGETS),
    'library_theorems': sum(len(re.findall(r'^theorem ', p.read_text(), re.M)) for p in proofs),
    'independent_imports': 'Mathlib only',
    'solution_admissions': 0,
    'challenge_intentional_placeholders': len(sync.TARGETS),
    'metadata_schema': 'official v0.4',
    'mathlib_revision': pin,
    'lean_compiled': False,
    'kernel_audit_executed': False,
    'comparator_executed': False,
}
(ROOT/'checks'/'source-audit.json').write_text(json.dumps(report, indent=2, sort_keys=True)+'\n')
print(json.dumps(report, indent=2, sort_keys=True))
