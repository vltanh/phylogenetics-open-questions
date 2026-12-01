#!/usr/bin/env python3
"""Static source/metadata checks only: does not elaborate or compile Lean."""
from pathlib import Path
import json
import re
import subprocess
import sys
import yaml
import jsonschema

ROOT = Path(__file__).resolve().parents[1]
NS = 'FixedRadiusHardness'


def strip_comments(text):
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith('/-', i):
            depth += 1
            i += 2
        elif depth and text.startswith('-/', i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif text.startswith('--', i):
            j = text.find('\n', i)
            i = len(text) if j < 0 else j
        else:
            out.append(text[i])
            i += 1
    assert depth == 0, 'Unclosed Lean block comment'
    return ''.join(out)


def main():
    subprocess.run([sys.executable, str(ROOT / 'checks/prepare_submission.py'), '--check'], check=True)
    folder = ROOT / 'lean/palomar' / NS
    targets = json.loads((ROOT / 'checks/targets.json').read_text())
    names = [t['name'] for t in targets]
    sources = list((ROOT / 'lean' / NS).glob('*.lean'))
    for path in (ROOT / 'lean').rglob('*.lean'):
        if path.name == 'Challenge.lean':
            continue
        text = strip_comments(path.read_text())
        assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b', text), path
    challenge = strip_comments((folder / 'Challenge.lean').read_text())
    assert len(re.findall(r'\bsorry\b', challenge)) == len(names)
    assert re.findall(r'^import (.*)$', challenge, re.M) == [NS + '.Defs']
    for stem in ('Defs',):
        text = strip_comments((ROOT / 'lean' / NS / (stem + '.lean')).read_text())
        assert not re.search(r'\b(theorem|lemma)\b', text), stem
        assert set(re.findall(r'^import (.*)$', text, re.M)) <= {'Mathlib', NS + '.Defs'}
    cfg = json.loads((folder / 'comparator.json').read_text())
    assert cfg['theorem_names'] == [NS + 'Challenge.' + name for name in names]
    assert set(cfg['permitted_axioms']) == {'propext', 'Quot.sound', 'Classical.choice'}
    meta = yaml.safe_load((folder / 'formalization.yaml').read_text())
    schema = json.loads((ROOT / 'checks/formalization-v0.4.schema.json').read_text())
    jsonschema.validate(meta, schema)
    assert {s['lean'] for s in meta['alignment']['statements']} == set(cfg['theorem_names'])
    assert meta['status']['sorry_count'] == meta['status']['sorry_in_definitions'] == 0
    assert 'kernel-checked' in meta['status']['scope'].lower()
    verified = json.loads((ROOT / 'checks/verification.json').read_text())
    assert verified['status'] == 'passed' and verified['original_target_axiom_audits'] == len(names)
    assert verified['comparator']['lean_kernel'] == verified['comparator']['nanoda_kernel'] == 'accepted'
    assert (ROOT / 'lean/lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.37.0-rc1'
    theorem_count = sum(len(re.findall(r'^theorem\s+', strip_comments(p.read_text()), re.M)) for p in sources)
    report = dict(status='pass', source_modules=len(sources), library_theorems=theorem_count,
                  exact_matching_targets=len(names), intentional_challenge_holes=len(names),
                  proof_admissions=0, definition_admissions=0, metadata_schema='official v0.4',
                  compiles_in_this_static_check=False,
                  recorded_verification=verified)
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
