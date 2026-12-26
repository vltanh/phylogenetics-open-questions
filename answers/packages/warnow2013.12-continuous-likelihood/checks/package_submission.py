"""Build and byte-check a deterministic standalone source archive."""

from hashlib import sha256
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

root = Path(__file__).resolve().parents[1]
archive = root / 'continuous-likelihood-palomar.zip'
files = [root / 'README.md']
for directory in ('checks', 'docs', 'lean'):
    files.extend(path for path in (root / directory).rglob('*')
                 if path.is_file() and not {'.lake', '__pycache__'}.intersection(path.parts))
with ZipFile(archive, 'w', ZIP_DEFLATED, compresslevel=9) as output:
    for path in sorted(files):
        item = ZipInfo(path.relative_to(root).as_posix(), (2026, 12, 3, 0, 0, 0))
        item.external_attr = 0o100644 << 16
        output.writestr(item, path.read_bytes(), ZIP_DEFLATED, compresslevel=9)
with ZipFile(archive) as output:
    assert output.testzip() is None
    for path in files:
        assert output.read(path.relative_to(root).as_posix()) == path.read_bytes()
digest = sha256(archive.read_bytes()).hexdigest()
(root / (archive.name + '.sha256')).write_text(f'{digest}  {archive.name}\n')
print(f'Archive payload verified, SHA-256 {digest}')
