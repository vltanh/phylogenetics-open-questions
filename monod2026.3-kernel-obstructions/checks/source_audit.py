#!/usr/bin/env python3
"""Source/metadata audit. This intentionally does not invoke Lean or Comparator."""
import importlib.util
import json
import re
from pathlib import Path
import yaml
import jsonschema

ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / 'lean'
spec = importlib.util.spec_from_file_location('sync', LEAN / 'scripts/sync_challenge_defs.py')
sync = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sync)
for name, expected in sync.generated().items():
    assert (sync.DEST/name).read_text() == expected, f'generated content differs: {name}'


def code_only(text):
    # Lean block comments may nest; remove them before source-token checks.
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith('/-', i):
            depth += 1; i += 2
        elif depth and text.startswith('-/', i):
            depth -= 1; i += 2
        elif depth:
            i += 1
        elif text.startswith('--', i):
            e = text.find('\n', i); i = len(text) if e < 0 else e
        else:
            out.append(text[i]); i += 1
    assert depth == 0
    return ''.join(out)


library = sorted((LEAN/'TropicalKernels').glob('*.lean'))
solution = sync.DEST/'Solution.lean'
for path in library+[solution, LEAN/'TropicalKernels.lean']:
    text = code_only(path.read_text())
    assert not re.search(r'\b(sorry|admit|sorryAx|axiom|native_decide|unsafe|implemented_by)\b', text), path
    assert 'import TropicalKernels.Challenge' not in text
challenge = code_only((sync.DEST/'Challenge.lean').read_text())
assert re.findall(r'^import (.+)$', challenge, re.M) == ['Mathlib']
assert len(re.findall(r'\bsorry\b', challenge)) == len(sync.TARGETS) == 42
assert not re.search(r'\b(axiom|admit|native_decide)\b', challenge)
meta = yaml.safe_load((sync.DEST/'formalization.yaml').read_text())
schema = json.loads((sync.DEST/'formalization.schema.json').read_text())
jsonschema.validate(meta, schema)
assert [s['lean'] for s in meta['alignment']['statements']] == [
    'TropicalKernelsChallenge.'+t['name'] for t in sync.TARGETS]
assert all(s['status'] == 'source-reviewed-uncompiled' for s in meta['alignment']['statements'])
assert meta['status']['sorry_count'] == meta['status']['sorry_in_definitions'] == 0
manifest = json.loads((LEAN/'lake-manifest.json').read_text())
mathlib = next(x for x in manifest['packages'] if x['name'] == 'mathlib')
assert mathlib['rev'] == '31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
assert 'v4.37.0-rc1' in (LEAN/'lean-toolchain').read_text()
assert (ROOT/'docs/paper.pdf').read_bytes().startswith(b'%PDF-')
assert (ROOT/'question.tsv').read_text().splitlines()[1].startswith('monod2026.3\t')
print(json.dumps(dict(targets=42, independent_challenge=True, verbatim_statements=True,
    verbatim_definition_blocks=3, library_and_solution_holes=0, added_axioms=0,
    metadata_schema='v0.4 valid', pinned_mathlib=True,
    compiled=False, kernel_checked=False, comparator_run=False, nanoda_run=False), indent=2))
