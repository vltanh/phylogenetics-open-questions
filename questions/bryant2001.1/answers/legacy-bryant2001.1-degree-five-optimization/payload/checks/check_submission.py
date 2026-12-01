#!/usr/bin/env python3
"""Check source-package structure and current Palomar metadata, without Lean compilation."""
from __future__ import annotations
import hashlib
import json
from pathlib import Path
import re
import tomllib
import yaml
import jsonschema

ROOT = Path(__file__).resolve().parents[1]
ALLOWED_AXIOMS = {'propext', 'Quot.sound', 'Classical.choice'}
SOURCE_TYPES = {'paper', 'book', 'web discussion', 'folklore', 'original-proof', 'other'}


class UniqueLoader(yaml.SafeLoader):
    pass


def mapping(loader, node, deep=False):
    result = {}
    for key, value in node.value:
        k = loader.construct_object(key, deep=deep)
        assert k not in result, f'Duplicate YAML key: {k}'
        assert k != '<<', 'YAML merge keys are not permitted'
        result[k] = loader.construct_object(value, deep=deep)
    return result


UniqueLoader.add_constructor(yaml.resolver.BaseResolver.DEFAULT_MAPPING_TAG, mapping)


def main():
    lean = ROOT / 'lean'
    manifests = list(lean.glob('palomar/*/formalization.yaml'))
    assert len(manifests) == 1
    metadata_path = manifests[0]
    metadata = yaml.load(metadata_path.read_text(), Loader=UniqueLoader)
    schema = json.loads((ROOT / 'checks/formalization-v0.4.schema.json').read_text())
    jsonschema.validate(metadata, schema)
    project = metadata['project']
    assert project['license'] == 'Apache-2.0'
    assert 'Apache License' in (ROOT / 'LICENSE').read_text()
    assert project['authors'] == ['The-Anh Vu-Le']
    assert project['responsible_maintainers'] == ['The-Anh Vu-Le']
    assert metadata['review']['status']
    sources = metadata['sources']
    assert all(s.get('type', 'other') in SOURCE_TYPES for s in sources)
    originals = [s for s in sources if s.get('type') == 'original-proof']
    if originals:
        assert all(s['relationship'] == 'other' for s in originals)
        assert all(s['relationship'] in {'background', 'other'} for s in sources)
    else:
        assert any(s['relationship'] in {'formalizes', 'adapts', 'independently-proves'} for s in sources)
    cfg = json.loads((metadata_path.parent / 'comparator.json').read_text())
    assert set(cfg) <= {'challenge_module', 'solution_module', 'theorem_names', 'definition_names', 'permitted_axioms', 'enable_nanoda'}
    assert cfg['challenge_module'] != cfg['solution_module']
    assert cfg['theorem_names'] and len(cfg['theorem_names']) == len(set(cfg['theorem_names']))
    assert set(cfg['permitted_axioms']) <= ALLOWED_AXIOMS
    alignment = {s['lean'] for s in metadata['alignment']['statements']}
    assert set(cfg['theorem_names']) <= alignment
    challenge = metadata_path.parent / 'Challenge.lean'
    assert len(challenge.read_text().splitlines()) <= 1000
    assert challenge.stat().st_size <= 102400
    files = list(ROOT.rglob('*.lean'))
    for p in files:
        assert not p.is_symlink(), p
        assert p.read_text().lstrip().startswith('module\n'), p
        assert len(p.read_text().splitlines()) <= 10000, p
    config = tomllib.loads((lean / 'lakefile.toml').read_text())
    manifest = json.loads((lean / 'lake-manifest.json').read_text())
    assert manifest['name'] == config['name']
    assert (lean / 'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.37.0-rc1'
    packages = manifest['packages']
    assert all(p['type'] == 'git' and re.fullmatch(r'[0-9a-f]{40}', p['rev']) for p in packages)
    assert all(re.fullmatch(r'https://github.com/[^/?#]+/[^/?#]+', p['url']) for p in packages)
    assert next(p['rev'] for p in packages if p['name'] == 'mathlib') == '31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
    assert sum(p.stat().st_size for p in ROOT.rglob('*') if p.is_file()) < 500 * 1024**2
    receipt = {
        'status': 'passed; static source and metadata checks only',
        'schema': 'formalization.yaml v0.4',
        'schema_sha256': hashlib.sha256((ROOT / 'checks/formalization-v0.4.schema.json').read_bytes()).hexdigest(),
        'project': config['name'], 'lean_files': len(files),
        'targets': len(cfg['theorem_names']),
        'challenge_lines': len(challenge.read_text().splitlines()),
        'challenge_bytes': challenge.stat().st_size,
        'lean_execution_by_this_check': 'not run', 'documented_lean_compilation': metadata['status']['compilation'], 'documented_comparator': metadata['status']['comparator'], 'palomar_submission': 'not made',
    }
    (ROOT / 'checks/submission-review.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps(receipt, indent=2))


if __name__ == '__main__':
    main()
