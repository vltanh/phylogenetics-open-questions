"""Check that the standalone source archive matches the package."""

from hashlib import sha256
import json
from pathlib import Path
import re
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT / 'submission.zip'
MANIFEST = ROOT / 'MANIFEST.json'
CHECKSUM = ROOT / 'submission.zip.sha256'
SKIP = {'.lake', '.git', '__pycache__', 'rendered', 'tmp'}


def payload():
    data = {p.relative_to(ROOT).as_posix(): p.read_bytes() for p in sorted(ROOT.rglob('*'))
            if not SKIP.intersection(p.relative_to(ROOT).parts) and p.is_file()
            and p not in (MANIFEST, ARCHIVE, CHECKSUM, ROOT / 'MANIFEST.sha256')
            and p.suffix not in {'.pyc', '.log', '.aux', '.out', '.fls', '.fdb_latexmk'}}
    pal = 'lean/palomar/FixedTaxonLikelihood/'
    wrappers = [re.findall(r'(?ms)^theorem (\w+)(.*?) := by', data[pal + side + '.lean'].decode())
                for side in ('Challenge', 'Solution')]
    assert wrappers[0] == wrappers[1]
    assert ['FixedTaxonLikelihoodChallenge.' + name for name, _ in wrappers[0]] == (
        json.loads(data[pal + 'comparator.json'])['theorem_names'])
    for name in ['docs/paper.tex', 'docs/paper.pdf', 'checks/verify.py', 'lean/lakefile.toml',
                 'lean/lean-toolchain', 'lean/lake-manifest.json', 'docs/FORMALIZATION.md']:
        assert name in data
    manifest = dict(format=1, verification='See docs/FORMALIZATION.md for proof coverage and checks.',
                    files=[dict(path=name, bytes=len(value), sha256=sha256(value).hexdigest())
                           for name, value in data.items()])
    data[MANIFEST.name] = (json.dumps(manifest, indent=2, ensure_ascii=False) + '\n').encode()
    return data


def digest():
    return sha256(ARCHIVE.read_bytes()).hexdigest() + '  submission.zip\n'


def build():
    data = payload()
    MANIFEST.write_bytes(data[MANIFEST.name])
    with ZipFile(ARCHIVE, 'w') as archive:
        for name, value in sorted(data.items()):
            entry = ZipInfo(name)
            entry.external_attr = 0o100644 << 16
            archive.writestr(entry, value, compress_type=ZIP_DEFLATED, compresslevel=9)
    CHECKSUM.write_text(digest())


def verify():
    if not __debug__:
        raise RuntimeError('Run this script with assertions enabled.')
    data = payload()
    assert MANIFEST.read_bytes() == data[MANIFEST.name]
    assert CHECKSUM.read_text() == digest()
    with ZipFile(ARCHIVE) as archive:
        assert archive.namelist() == sorted(data)
        for entry in archive.infolist():
            assert archive.read(entry) == data[entry.filename]
    print(digest().strip())


if __name__ == '__main__':
    verify()
