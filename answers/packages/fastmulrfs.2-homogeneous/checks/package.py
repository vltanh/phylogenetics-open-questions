"""Check the public proof interfaces and construct or verify the Lean source archive."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import zipfile

import yaml

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT/'lean'
TGT = LEAN/'palomar/FastMulRFSCritical'
ARCHIVE = ROOT/'submission.zip'


def check():
    cfg = json.loads((TGT/'comparator.json').read_text())
    doc = yaml.safe_load((TGT/'formalization.yaml').read_text())
    expected = cfg['theorem_names']
    assert expected == [item['lean'] for item in doc['alignment']['statements']]
    assert all(item['status'] == 'lean-verified' for item in doc['alignment']['statements'])
    audit = (LEAN/'scripts/Audit.lean').read_text()
    required = next(line for line in audit.splitlines() if 'let required : List Name' in line)
    assert re.findall(r'FastMulRFSCriticalChallenge\.\w+', required) == expected
    assert 'collectAxioms' in audit and audit.endswith('#verify_pr\n')
    pattern = r'^theorem (\w+)\s+(.*?) :=(?= by\b|\n  FastMulRFSCritical\.)'
    lib = {}
    for f in sorted((LEAN/'FastMulRFSCritical').glob('*.lean')):
        src = f.read_text()
        assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',src)
        prefix = 'five_' if f.stem.startswith('Five') else ''
        for k, stmt in re.findall(pattern,src,re.M|re.S):
            assert prefix+k not in lib
            lib[prefix+k] = stmt
    for name in ('Challenge','Solution'):
        src = (TGT/(name+'.lean')).read_text()
        targets = re.findall(pattern,src,re.M|re.S)
        assert ['FastMulRFSCriticalChallenge.'+k for k,_ in targets] == expected
        assert all(lib[k].split() == header.split() for k,header in targets)
        if name == 'Challenge':
            assert src.count('  sorry') == len(expected)
            assert set(re.findall(r'^public import FastMulRFSCritical\.(\w+)',src,re.M)) == {
                'Defs','Trees','FiveDefs','Laws','Sparse','StateDefs','StateLaw','FlowDefs'}
        else:
            assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',src)
    pin = json.loads((LEAN/'lake-manifest.json').read_text())
    assert next(dep for dep in pin['packages'] if dep['name'] == 'mathlib')['rev'] == (
        '31ce06eaadf4a200c0e1407c5f10953cf606b8f8')


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    parser = argparse.ArgumentParser()
    parser.add_argument('--build', action='store_true')
    opts = parser.parse_args()
    check()
    data = {'FastMulRFSCritical/'+p.relative_to(LEAN).as_posix(): p.read_bytes()
            for p in sorted(LEAN.rglob('*'))
            if not {'.lake','.git','__pycache__'}.intersection(p.parts) and p.is_file()}
    assert data['FastMulRFSCritical/LICENSE'] == (ROOT/'LICENSE').read_bytes()
    if opts.build:
        with zipfile.ZipFile(ARCHIVE,'w') as z:
            for name,content in data.items():
                info = zipfile.ZipInfo(name,(2026,12,3,0,0,0))
                info.external_attr = 0o100644 << 16
                z.writestr(info,content,compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)
    with zipfile.ZipFile(ARCHIVE) as z:
        assert z.namelist() == list(data) and z.testzip() is None
        assert all(z.read(name) == s for name,s in data.items())
    def entry(path):
        return hashlib.sha256(path.read_bytes()).hexdigest()+'  '+path.relative_to(ROOT).as_posix()+'\n'

    checksum = ROOT/'submission.zip.sha256'
    manifest = ROOT/'MANIFEST.sha256'
    if opts.build:
        checksum.write_text(entry(ARCHIVE))
    assert checksum.read_text() == entry(ARCHIVE)
    if opts.build:
        manifest.write_text(''.join(entry(p) for p in sorted(ROOT.rglob('*'))
                                    if p.is_file() and p != manifest and not
                                    {'.lake', '.git', '__pycache__'}.intersection(p.parts)))
    items = manifest.read_text().splitlines(keepends=True)
    assert items and all(entry(ROOT/line.strip().split('  ', 1)[1]) == line for line in items)
    print(entry(ARCHIVE).strip())


if __name__ == '__main__':
    main()
