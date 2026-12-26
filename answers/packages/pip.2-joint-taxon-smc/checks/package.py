"""Build or verify the deterministic standalone Lean source archive."""

from argparse import ArgumentParser
from hashlib import sha256
from io import BytesIO
import json
import re
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

from sync_palomar import LEAN, MODULE, ROOT, sync


SUBMISSION = ROOT / 'submission'
ARCHIVE = SUBMISSION / 'source.zip'
MANIFEST = SUBMISSION / 'manifest.json'
CHECKSUM = SUBMISSION / 'SHA256SUMS'


def verify_sources():
    sync(check=True)
    palomar = LEAN / 'palomar' / MODULE
    checked = list((LEAN / MODULE).glob('*.lean')) + [palomar / 'Solution.lean']
    assert all(not re.search(r'\b(sorry|admit)\b', path.read_text()) for path in checked)
    pins = json.loads((LEAN / 'lake-manifest.json').read_text())['packages']
    assert all(re.fullmatch(r'[0-9a-f]{40}', pin['rev']) for pin in pins)
    assert (LEAN / 'formalization.yaml').read_bytes() == (palomar / 'formalization.yaml').read_bytes()
    return next(pin['rev'] for pin in pins if pin['name'] == 'mathlib')


def archive_contents():
    inputs = {name: ROOT / name for name in ('.gitignore', 'LICENSE', 'README.md', 'RESEARCH.md')}
    for folder in ('docs', 'checks', 'lean'):
        for path in (ROOT / folder).rglob('*'):
            relative = path.relative_to(ROOT)
            if path.is_file() and not {'.lake', '__pycache__'}.intersection(relative.parts):
                inputs[relative.as_posix()] = path
    raw = BytesIO()
    files = {}
    with ZipFile(raw, 'w') as zip_output:
        for name, path in sorted(inputs.items()):
            content = path.read_bytes()
            entry = ZipInfo(name)
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            zip_output.writestr(entry, content, compress_type=ZIP_DEFLATED, compresslevel=9)
            files[name] = sha256(content).hexdigest()
    return raw.getvalue(), files


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    parser.add_argument('--source-commit')
    parser.add_argument('--source-tree')
    args = parser.parse_args()
    mathlib = verify_sources()
    source, hashes = archive_contents()
    if args.check:
        old_manifest = json.loads(MANIFEST.read_text())
        source_commit = old_manifest['source_commit']
        source_tree = old_manifest['source_tree']
    else:
        source_commit, source_tree = args.source_commit, args.source_tree
    assert all(value and re.fullmatch(r'[0-9a-f]{40}', value)
               for value in (source_commit, source_tree))
    archive_digest = sha256(source).hexdigest()
    manifest = {
        'question_id': 'pip.2',
        'source_commit': source_commit,
        'source_tree': source_tree,
        'source_repository_url': 'https://github.com/vltanh/phylogenetics-open-questions',
        'archive': {'path': ARCHIVE.name, 'bytes': len(source), 'sha256': archive_digest},
        'project_path': 'lean',
        'metadata_path': 'lean/formalization.yaml',
        'comparator_path': f'lean/palomar/{MODULE}/comparator.json',
        'paper_path': 'docs/paper.pdf',
        'lean_toolchain': (LEAN / 'lean-toolchain').read_text().strip(),
        'mathlib_revision': mathlib,
        'files': hashes,
    }
    manifest_data = (json.dumps(manifest, indent=2) + '\n').encode()
    checksum = (f'{archive_digest}  {ARCHIVE.name}\n'
                f'{sha256(manifest_data).hexdigest()}  {MANIFEST.name}\n')
    if args.check:
        assert ARCHIVE.read_bytes() == source, 'archive content differs'
        assert MANIFEST.read_bytes() == manifest_data, 'manifest content differs'
        assert CHECKSUM.read_text() == checksum, 'checksums differ'
    else:
        SUBMISSION.mkdir(exist_ok=True)
        ARCHIVE.write_bytes(source)
        MANIFEST.write_bytes(manifest_data)
        CHECKSUM.write_text(checksum)
    print(checksum, end='')


if __name__ == '__main__':
    main()
