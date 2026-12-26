#!/usr/bin/env python3
"""Static submission checks. This script does not run Lean or verify proof terms."""
from pathlib import Path
import json
import re
import sys

import jsonschema
import yaml


def without_comments(source):
    out = []
    depth = 0
    i = 0
    while i < len(source):
        if source.startswith('/-', i):
            depth += 1
            i += 2
        elif depth and source.startswith('-/', i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif source.startswith('--', i):
            end = source.find('\n', i)
            i = len(source) if end < 0 else end
        else:
            out.append(source[i])
            i += 1
    assert depth == 0, 'Unclosed Lean block comment'
    return ''.join(out)


def audit(root):
    project = root / 'lean'
    comparators = list((project / 'palomar').glob('*/comparator.json'))
    assert len(comparators) == 1
    config_path = comparators[0]
    cfg = json.loads(config_path.read_text())
    assert cfg['enable_nanoda'] is True
    assert set(cfg['permitted_axioms']) == {'propext', 'Classical.choice', 'Quot.sound'}
    targets = cfg['theorem_names']
    assert targets and len(targets) == len(set(targets))
    challenge = project / 'palomar' / (cfg['challenge_module'].replace('.', '/') + '.lean')
    solution = project / 'palomar' / (cfg['solution_module'].replace('.', '/') + '.lean')
    assert challenge.is_file() and solution.is_file()
    challenge_text = without_comments(challenge.read_text())
    imports = re.findall(r'^\s*(?:public\s+)?import\s+(\S+)', challenge_text, re.M)
    assert imports == ['Mathlib'], imports
    holes = len(re.findall(r'\bsorry\b', challenge_text))
    assert holes == len(targets), (holes, len(targets))
    scanned = []
    for p in sorted(project.rglob('*.lean')):
        if p == challenge or '.lake' in p.parts:
            continue
        text = without_comments(p.read_text())
        assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b', text), str(p)
        assert not re.search(r'^\s*(?:public\s+)?import\s+\S*Challenge\b', text, re.M), str(p)
        scanned.append(p.relative_to(root).as_posix())
    schema = json.loads((root/'checks'/'formalization-v0.4.schema.json').read_text())
    metadata = yaml.safe_load((config_path.parent/'formalization.yaml').read_text())
    errors = list(jsonschema.Draft202012Validator(schema).iter_errors(metadata))
    assert not errors, '\n'.join(str(e) for e in errors)
    lock = json.loads((project/'lake-manifest.json').read_text())
    mathlib = next(p for p in lock['packages'] if p['name'] == 'mathlib')
    assert mathlib['rev'] == '31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
    assert (project/'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.37.0-rc1'
    report = {'package': root.name, 'independent_targets': len(targets),
              'intentional_challenge_holes': holes, 'proof_files_scanned': scanned,
              'metadata_schema': 'v0.4', 'schema_validation': 'passed',
              'source_placeholder_scan': 'passed', 'lean_compiled': False,
              'kernel_or_comparator_run': False}
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    audit(Path(sys.argv[1]).resolve() if len(sys.argv)>1 else Path(__file__).resolve().parents[1])
