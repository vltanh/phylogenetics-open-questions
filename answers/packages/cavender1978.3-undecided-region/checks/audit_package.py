#!/usr/bin/env python3
"""Static source, metadata and archive audit. This does not execute Lean."""
from pathlib import Path
import hashlib
import json
import re
import zipfile
import jsonschema
import yaml

ROOT = Path(__file__).resolve().parents[1]


def head(text, name):
    start = text.index('theorem '+name+' ')
    end = text.index(':= by', start)
    return ' '.join(text[start:end].split())


def main():
    pal = ROOT/'lean/palomar/QuartetDesign'
    config = json.loads((pal/'comparator.json').read_text())
    targets = json.loads((ROOT/'checks/targets.json').read_text())
    defs = (ROOT/'lean/QuartetDesign/Defs.lean').read_text()
    body = defs.split('namespace QuartetDesign\n', 1)[1].rsplit('end QuartetDesign', 1)[0].strip()
    challenge = (pal/'Challenge.lean').read_text()
    solution = (pal/'Solution.lean').read_text()
    for text in (challenge, solution):
        got = text.split('namespace QuartetDesignChallenge\n', 1)[1].split('\ntheorem', 1)[0].strip()
        assert got == body, 'independent definitions differ'
    assert config['definition_names'] == []
    fixed = re.findall(r'^(?:noncomputable )?(?:def|abbrev)\s+(\w+)\b', body, re.M)
    assert fixed and len(fixed) == len(set(fixed))
    prod = '\n'.join(p.read_text() for p in sorted((ROOT/'lean/QuartetDesign').glob('*.lean')))
    for name in targets:
        assert head(prod, name) == head(challenge, name) == head(solution, name), name
    assert len(re.findall(r'\bsorry\b', challenge)) == len(targets)
    for p in (ROOT/'lean').rglob('*.lean'):
        if p.name == 'Challenge.lean':
            continue
        assert not re.search(r'\b(sorry|admit|native_decide)\b|^\s*axiom\b', p.read_text(), re.M), p
    assert config['theorem_names'] == ['QuartetDesignChallenge.'+t for t in targets]
    assert config['enable_nanoda'] is True
    assert set(config['permitted_axioms']) == {'propext', 'Quot.sound', 'Classical.choice'}
    schema = json.loads((ROOT/'checks/formalization-v0.4.schema.json').read_text())
    meta = yaml.safe_load((pal/'formalization.yaml').read_text())
    jsonschema.validate(meta, schema)
    files = {}
    manifest = ROOT/'MANIFEST.sha256'
    if manifest.exists():
        for line in manifest.read_text().splitlines():
            digest, name = line.split('  ', 1)
            data = (ROOT/name).read_bytes()
            assert hashlib.sha256(data).hexdigest() == digest, name
            files[name] = data
        files['MANIFEST.sha256'] = manifest.read_bytes()
        with zipfile.ZipFile(ROOT/'submission.zip') as z:
            assert z.testzip() is None
            assert set(z.namelist()) == {ROOT.name+'/'+x for x in files}
            for name, data in files.items():
                assert z.read(ROOT.name+'/'+name) == data, name
        expected = (ROOT/'submission.zip.sha256').read_text().split()[0]
        assert hashlib.sha256((ROOT/'submission.zip').read_bytes()).hexdigest() == expected
    print(json.dumps({'targets': len(targets), 'independent_definitions': len(fixed),
                      'metadata': 'official v0.4 schema valid', 'source_admissions': 0,
                      'archive_members_checked': len(files), 'scope': 'source and archive'}, indent=2))


if __name__ == '__main__':
    main()
