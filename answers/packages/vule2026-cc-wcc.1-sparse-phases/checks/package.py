"""Check proof interfaces, dependency pins and the source distribution."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import zipfile

import yaml


ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / 'lean'
LIB = 'ClusterCuts'
PAL = LEAN / 'palomar' / LIB
ZIP = ROOT / 'cluster-cuts-palomar.zip'
SHA = ROOT / 'cluster-cuts-palomar.zip.sha256'
MANIFEST = ROOT / 'MANIFEST.sha256'


def signatures(src):
    headers = re.findall(r'^theorem ([\w.]+)(\s+.*?) := by\s*\n', src, re.S | re.M)
    assert len(headers) == len(re.findall(r'^theorem ', src, re.M))
    return [(name, header.split()) for name, header in headers]


def clean(src):
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|sorryAx)\b', src)


def interfaces():
    cfg = json.loads((PAL / 'comparator.json').read_text())
    doc = yaml.safe_load((PAL / 'formalization.yaml').read_text())
    expected = cfg['theorem_names']
    assert expected and len(set(expected)) == len(expected)
    assert set(cfg['permitted_axioms']) == {'propext', 'Classical.choice', 'Quot.sound'}
    assert expected == [s['lean'] for s in doc['alignment']['statements']]
    assert all(s['status'] == 'lean-verified' for s in doc['alignment']['statements'])
    audit = (LEAN / 'scripts/Audit.lean').read_text()
    required = next(line for line in audit.splitlines() if 'let required : List Name' in line)
    assert re.findall(LIB + r'Challenge\.\w+', required) == expected
    assert 'collectAxioms' in audit and audit.endswith('#verify_pr\n')
    statements = {}
    modules = {}
    for path in sorted((LEAN / LIB).glob('*.lean')):
        src = path.read_text()
        clean(src)
        assert 'import all ' + LIB + '.' + path.stem + '\n' in audit
        for key, header in signatures(src):
            assert key not in statements
            statements[key] = header
            modules[key] = path.relative_to(ROOT).as_posix()
    assert set(expected) <= {LIB + 'Challenge.' + k for k in statements}
    assert [(m['declaration'], m['file']) for m in doc['status']['main_results']] == [
        (LIB + '.' + k, modules[k]) for k in (x.split('.')[-1] for x in expected)]
    for name in ('Challenge', 'Solution'):
        src = (PAL / (name + '.lean')).read_text()
        targets = signatures(src)
        assert [LIB + 'Challenge.' + k for k, _ in targets] == expected
        assert all(statements[k] == header for k, header in targets)
        imports = set(re.findall(r'^public import ' + LIB + r'\.(\w+)', src, re.M))
        if name == 'Challenge':
            assert src.count('  sorry') == len(expected)
            assert imports == {'Defs', 'NetDefs', 'BlockDefs', 'CalibrationDefs', 'QuotientGeneralDefs'}
            for module in imports:
                assert not signatures((LEAN / LIB / (module + '.lean')).read_text())
        else:
            assert imports == {'Main'}
            clean(src)
    pins = json.loads((LEAN / 'lake-manifest.json').read_text())
    assert next(d['rev'] for d in pins['packages'] if d['name'] == 'mathlib') == (
        '31ce06eaadf4a200c0e1407c5f10953cf606b8f8')


def checksum(path):
    return hashlib.sha256(path.read_bytes()).hexdigest() + '  ' + path.relative_to(ROOT).as_posix() + '\n'


def distribution(build):
    files = [ROOT / 'README.md']
    for directory in ('lean', 'checks', 'docs'):
        files.extend(path for path in (ROOT / directory).rglob('*')
                     if not {'.lake', '.git', '__pycache__'}.intersection(path.parts)
                     and path.is_file())
    data = {p.relative_to(LEAN).as_posix(): p.read_bytes()
            for p in sorted(files) if LEAN in p.parents}
    assert {'LICENSE', 'README.md', 'lakefile.toml', 'lean-toolchain'} <= set(data)
    if build:
        with zipfile.ZipFile(ZIP, 'w') as archive:
            for name, content in data.items():
                archive.writestr(zipfile.ZipInfo(name), content, compress_type=zipfile.ZIP_DEFLATED)
        SHA.write_text(checksum(ZIP))
    with zipfile.ZipFile(ZIP) as archive:
        assert archive.namelist() == list(data)
        assert all(archive.read(name) == content for name, content in data.items())
    assert SHA.read_text() == checksum(ZIP)
    manifest = ''.join(checksum(p) for p in sorted(files + [ZIP, SHA]))
    if build:
        MANIFEST.write_text(manifest)
    assert MANIFEST.read_text() == manifest
    print(checksum(ZIP).rstrip())


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run the checker with assertions enabled')
    parser = argparse.ArgumentParser()
    parser.add_argument('--build', action='store_true')
    opts = parser.parse_args()
    interfaces()
    distribution(opts.build)
