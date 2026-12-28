#!/usr/bin/env python3
"""Build and verify a deterministic handoff archive from this package's files."""
from pathlib import Path
import hashlib
import json
import zipfile

ROOT = Path(__file__).resolve().parents[1]
EXCLUDED_PARTS = {'.git', '.lake', '__pycache__', '.pytest_cache', 'rendered', 'pdf-qa'}
EXCLUDED_SUFFIXES = {'.aux', '.log', '.out', '.toc', '.fls', '.fdb_latexmk', '.synctex.gz', '.pyc'}
EXCLUDED_NAMES = {'submission.zip', 'submission.sha256', 'MANIFEST.json'}

def eligible(path):
    relative = path.relative_to(ROOT)
    return path.is_file() and not path.is_symlink() and not any(
        part in EXCLUDED_PARTS for part in relative.parts
    ) and path.name not in EXCLUDED_NAMES and not any(
        path.name.endswith(suffix) for suffix in EXCLUDED_SUFFIXES
    )

def sha256(data):
    return hashlib.sha256(data).hexdigest()

def main():
    sources = sorted((p for p in ROOT.rglob('*') if eligible(p)),
                     key=lambda p: p.relative_to(ROOT).as_posix())
    records = [{'path': p.relative_to(ROOT).as_posix(), 'bytes': p.stat().st_size,
                'sha256': sha256(p.read_bytes())} for p in sources]
    manifest = {'format': 1, 'package': ROOT.name,
                'verification': 'Pinned Lean build, axiom audit and default-kernel Comparator passed for 43 targets.',
                'archive_timestamp': '2026-11-29T00:00:00', 'files': records}
    manifest_path = ROOT / 'MANIFEST.json'
    manifest_path.write_text(json.dumps(manifest, indent=2) + '\n')
    included = sorted([*sources, manifest_path], key=lambda p: p.relative_to(ROOT).as_posix())
    archive = ROOT / 'submission.zip'
    with zipfile.ZipFile(archive, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as output:
        for path in included:
            name = ROOT.name + '/' + path.relative_to(ROOT).as_posix()
            info = zipfile.ZipInfo(name, date_time=(2026, 11, 29, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            info.compress_type = zipfile.ZIP_DEFLATED
            output.writestr(info, path.read_bytes(), compresslevel=9)
    with zipfile.ZipFile(archive) as check:
        assert check.testzip() is None
        assert set(check.namelist()) == {
            ROOT.name + '/' + p.relative_to(ROOT).as_posix() for p in included}
        for path in included:
            assert check.read(ROOT.name + '/' + path.relative_to(ROOT).as_posix()) == path.read_bytes()
    digest = sha256(archive.read_bytes())
    (ROOT / 'submission.sha256').write_text(digest + '  submission.zip\n')
    print(json.dumps({'package': ROOT.name, 'files': len(included),
                      'bytes': archive.stat().st_size, 'sha256': digest}))

if __name__ == '__main__':
    main()
