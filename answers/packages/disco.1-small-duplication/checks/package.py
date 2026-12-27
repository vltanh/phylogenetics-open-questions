"""Check the public proof interfaces and construct or verify the Lean source archive."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import tarfile
import gzip
import io

import yaml

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT/'lean'
TGT = LEAN/'palomar/DiscoSmallDuplication'
ARCHIVE = ROOT/'palomar-disco-small-duplication.tar.gz'


def check():
    cfg = json.loads((TGT/'comparator.json').read_text())
    doc = yaml.safe_load((TGT/'formalization.yaml').read_text())
    expected = cfg['theorem_names']
    assert expected == [item['lean'] for item in doc['alignment']['statements']]
    assert all(item['status'] == 'lean-verified' for item in doc['alignment']['statements'])
    audit = (LEAN/'scripts/Audit.lean').read_text()
    required = next(line for line in audit.splitlines() if 'let required : List Name' in line)
    assert re.findall(r'DiscoSmallDuplicationChallenge\.\w+', required) == expected
    assert 'collectAxioms' in audit and audit.endswith('#verify_pr\n')
    pattern = r'^theorem (\w+)\s+(.*?) :=(?= by\b|\n  DiscoSmallDuplication\.)'
    lib = {}
    for f in sorted((LEAN/'DiscoSmallDuplication').glob('*.lean')):
        src = f.read_text()
        assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',src)
        lib.update(re.findall(pattern,src,re.M|re.S))
    for name in ('Challenge','Solution'):
        src = (TGT/(name+'.lean')).read_text()
        targets = re.findall(pattern,src,re.M|re.S)
        assert ['DiscoSmallDuplicationChallenge.'+k for k,_ in targets] == expected
        assert all(lib[k].split() == header.split() for k,header in targets)
        if name == 'Challenge':
            assert src.count('  sorry') == len(expected)
            assert set(re.findall(r'^public import DiscoSmallDuplication\.(\w+)',src,re.M)) == {
                'Defs','RootDefs','ScanDefs','TieDefs','BiasDefs','CommonDefs'}
        else:
            assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',src)
    pin = json.loads((LEAN/'lake-manifest.json').read_text())
    assert next(dep for dep in pin['packages'] if dep['name'] == 'mathlib')['rev'] == (
        '31ce06eaadf4a200c0e1407c5f10953cf606b8f8')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--build', action='store_true')
    opts = parser.parse_args()
    check()
    data = {p.relative_to(LEAN).as_posix(): p.read_bytes()
            for p in sorted(LEAN.rglob('*'))
            if not {'.lake','.git','__pycache__'}.intersection(p.parts) and p.is_file()}
    if opts.build:
        with ARCHIVE.open('wb') as raw, gzip.GzipFile(
                filename='', fileobj=raw, mode='wb', mtime=0) as stream:
            with tarfile.open(fileobj=stream, mode='w') as archive:
                for name, content in data.items():
                    member = tarfile.TarInfo(name)
                    member.size = len(content)
                    archive.addfile(member, io.BytesIO(content))
    with tarfile.open(ARCHIVE, 'r:gz') as archive:
        assert archive.getnames() == list(data)
        for name, content in data.items():
            assert archive.extractfile(name).read() == content
    print(hashlib.sha256(ARCHIVE.read_bytes()).hexdigest(), ARCHIVE.name)


if __name__ == '__main__':
    main()
