#!/usr/bin/env python3
"""Source-level packaging checks. This script never invokes Lean or claims elaboration."""
from pathlib import Path
import importlib.util
import json
import re

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / 'lean'
PALOMAR = LEAN / 'palomar' / 'QuartetErrors'
spec = importlib.util.spec_from_file_location('package_targets', LEAN / 'scripts' / 'package_targets.py')
package_targets = importlib.util.module_from_spec(spec)
spec.loader.exec_module(package_targets)


def normalize(value):
    return ' '.join(value.split())


def strip_comments(value):
    # The source files use non-nested block comments; preserve line structure.
    value = re.sub(r'/\-.*?\-/', '', value, flags=re.S)
    return re.sub(r'--[^\n]*', '', value)


def main():
    targets = package_targets.TARGETS
    challenge = (PALOMAR / 'Challenge.lean').read_text()
    solution = (PALOMAR / 'Solution.lean').read_text()
    assert re.findall(r'^import (.+)$', challenge, re.M) == ['QuartetErrors.Defs']
    assert re.findall(r'^import (.+)$', solution, re.M) == ['QuartetErrors.Main']
    names = [name for _, name, _, _ in targets]
    assert len(names) == len(set(names)) == 24
    for text in [challenge, solution]:
        assert re.findall(r'^theorem (\w+)', text, re.M) == names
    for module, name, args, _ in targets:
        original = (LEAN / 'QuartetErrors' / f'{module}.lean').read_text()
        signature = normalize(package_targets.signature(original, name))
        assert normalize(package_targets.signature(challenge, name)) == signature, name
        assert normalize(package_targets.signature(solution, name)) == signature, name
        assert f'exact QuartetErrors.{name} {args}'.rstrip() in solution, name
    assert len(re.findall(r'\bsorry\b', strip_comments(challenge))) == 24
    proof_files = sorted((LEAN / 'QuartetErrors').glob('*.lean')) + [PALOMAR / 'Solution.lean']
    assert len(proof_files) == 8
    for path in proof_files:
        assert not re.search(r'\b(sorry|admit|axiom|unsafe)\b', strip_comments(path.read_text())), path
    config = json.loads((PALOMAR / 'comparator.json').read_text())
    assert config['theorem_names'] == ['QuartetErrorsChallenge.' + name for name in names]
    assert config['definition_names'] == []
    assert config['enable_nanoda'] is True
    assert config['permitted_axioms'] == ['propext', 'Quot.sound', 'Classical.choice']
    audit = (LEAN / 'scripts' / 'Audit.lean').read_text()
    expected_imports = {'QuartetErrors.' + path.stem for path in proof_files}
    assert set(re.findall(r'^import all (.+)$', audit, re.M)) == expected_imports
    for name in names:
        assert '``QuartetErrors.' + name in audit
        assert '``QuartetErrorsChallenge.' + name in audit
    for filename in ['README.md', 'VERIFICATION.md', 'RESEARCH_NOTES.md', 'SUBMISSION.md',
                     'docs/paper.tex', 'docs/paper.pdf', 'lean/lean-toolchain',
                     'lean/lakefile.toml', 'lean/lake-manifest.json']:
        assert (ROOT / filename).is_file(), filename
    assert (ROOT / 'docs/paper.pdf').read_bytes().startswith(b'%PDF-')
    schema_status = 'not checked: optional packages unavailable'
    try:
        import yaml
        import jsonschema
    except ImportError:
        pass
    else:
        meta = yaml.safe_load((PALOMAR / 'formalization.yaml').read_text())
        schema = json.loads((ROOT / 'checks/formalization-v0.4.schema.json').read_text())
        jsonschema.Draft7Validator(schema).validate(meta)
        assert meta['status']['sorry_count'] == 0
        assert meta['alignment']['status'] == 'source-reviewed-uncompiled'
        assert [x['lean'] for x in meta['alignment']['statements']] == config['theorem_names']
        schema_status = 'v0.4 metadata valid'
    print({'targets': len(names), 'identical_signatures': len(names),
           'proof_files_without_admissions': len(proof_files),
           'challenge_placeholders': 24, 'schema': schema_status,
           'lean_compilation': 'not run', 'kernel_comparator_nanoda': 'not run'})


if __name__ == '__main__':
    main()
