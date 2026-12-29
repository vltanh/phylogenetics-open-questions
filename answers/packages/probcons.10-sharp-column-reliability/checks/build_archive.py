"""Rebuild the pinned standalone source archive without running Lean."""
from hashlib import sha256
import json
from pathlib import Path
import re
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT / 'palomar-source.zip'
DIGEST = ROOT / 'palomar-source.zip.sha256'
NAMESPACE = 'ColumnReliability'
IGNORED = {'.lake', '__pycache__'}
TEMPORARY = {'.aux', '.log', '.out', '.pyc', '.xdv'}


def build_archive():
    palomar = ROOT / 'lean' / 'palomar' / NAMESPACE
    challenge = (palomar / 'Challenge.lean').read_text()
    solution = (palomar / 'Solution.lean').read_text()
    comparator = json.loads((palomar / 'comparator.json').read_text())
    names = re.findall(r'^theorem (\w+)', challenge, re.M)
    assert names == re.findall(r'^theorem (\w+)', solution, re.M)
    assert [f'{NAMESPACE}Challenge.{name}' for name in names] == comparator['theorem_names']
    assert (ROOT / 'docs' / 'paper.pdf').exists()

    payload = {}
    for path in sorted(ROOT.rglob('*')):
        relative = path.relative_to(ROOT)
        if (path.is_file() and path not in {ARCHIVE, DIGEST, ROOT / 'SHA256SUMS'}
                and not set(relative.parts) & IGNORED and path.suffix not in TEMPORARY):
            payload[relative.as_posix()] = path.read_bytes()
    hashes = ''.join(f'{sha256(data).hexdigest()}  {name}\n' for name, data in payload.items())
    payload['SHA256SUMS'] = hashes.encode()
    with ZipFile(ARCHIVE, 'w', ZIP_DEFLATED, compresslevel=9) as archive:
        for name, data in sorted(payload.items()):
            info = ZipInfo(f'{NAMESPACE}-source/{name}')
            info.compress_type = ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            archive.writestr(info, data, compress_type=ZIP_DEFLATED, compresslevel=9)

    with ZipFile(ARCHIVE) as archive:
        assert archive.testzip() is None
        for name, data in payload.items():
            assert archive.read(f'{NAMESPACE}-source/{name}') == data
    digest = sha256(ARCHIVE.read_bytes()).hexdigest()
    DIGEST.write_text(f'{digest}  {ARCHIVE.name}\n')
    print(f'Archive entries verified. SHA-256 {digest}')


if __name__ == '__main__':
    build_archive()
