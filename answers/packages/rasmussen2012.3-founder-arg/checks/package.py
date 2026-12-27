"""Build or verify the deterministic standalone Lean source archive."""

from argparse import ArgumentParser
from hashlib import sha256
from io import BytesIO
import json
import re
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

from sync_palomar import LEAN, MODULE, ROOT, sync


ARCHIVE = ROOT / 'palomar-source.zip'
CHECKSUM = ARCHIVE.with_name(ARCHIVE.name + '.sha256')


def verify_sources():
    sync(check=True)
    checked = list((LEAN / MODULE).glob('*.lean'))
    checked.append(LEAN / 'palomar' / MODULE / 'Solution.lean')
    assert all(not re.search(r'\b(sorry|admit)\b', path.read_text()) for path in checked)
    manifest = json.loads((LEAN / 'lake-manifest.json').read_text())
    assert all(re.fullmatch(r'[0-9a-f]{40}', pin['rev']) for pin in manifest['packages'])


def archive_bytes():
    inputs = {name: ROOT / name for name in ('.gitignore', 'LICENSE', 'README.md', 'LEAN.md')}
    for folder in ('lean', 'docs', 'checks'):
        for path in (ROOT / folder).rglob('*'):
            relative = path.relative_to(ROOT)
            if path.is_file() and not {'.lake', '__pycache__'}.intersection(relative.parts):
                inputs[relative.as_posix()] = path
    contents = {name: path.read_bytes() for name, path in sorted(inputs.items())}
    manifest = ''.join(f'{sha256(content).hexdigest()}  {name}\n' for name, content in contents.items())
    contents['SHA256SUMS'] = manifest.encode()
    raw = BytesIO()
    with ZipFile(raw, 'w') as zip_output:
        for name, content in sorted(contents.items()):
            entry = ZipInfo(f'{MODULE}-source/{name}')
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            zip_output.writestr(entry, content, compress_type=ZIP_DEFLATED, compresslevel=9)
    return raw.getvalue()


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    verify_sources()
    source = archive_bytes()
    digest = f'{sha256(source).hexdigest()}  {ARCHIVE.name}\n'
    if args.check:
        assert ARCHIVE.read_bytes() == source
        assert CHECKSUM.read_text() == digest
    else:
        ARCHIVE.write_bytes(source)
        CHECKSUM.write_text(digest)
    print(digest.strip())


if __name__ == '__main__':
    main()
