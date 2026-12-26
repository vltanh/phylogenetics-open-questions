#!/usr/bin/env python3
"""Reproducible complete Palomar archive, manifest and independent hash check."""
import argparse
import hashlib
import json
import pathlib
import zipfile

ROOT = pathlib.Path(__file__).resolve().parents[1]
EXCLUDED = {'submission.zip', 'MANIFEST.json', 'SHA256SUMS'}
SUFFIXES = {'.aux', '.log', '.out', '.fls', '.fdb_latexmk', '.pyc'}


def source_files():
    return sorted(p for p in ROOT.rglob('*') if p.is_file()
                  and p.relative_to(ROOT).as_posix() not in EXCLUDED
                  and not any(x in {'.git', '.lake', '__pycache__', 'rendered'} for x in p.parts)
                  and p.suffix not in SUFFIXES)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def main():
    parser = argparse.ArgumentParser(); parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    paths = source_files()
    entries = {p.relative_to(ROOT).as_posix(): {'sha256': sha(p.read_bytes()), 'bytes': p.stat().st_size}
               for p in paths}
    manifest = json.dumps({'format': 1, 'files': entries}, indent=2, sort_keys=True) + '\n'
    if not args.check:
        (ROOT / 'MANIFEST.json').write_text(manifest)
        with zipfile.ZipFile(ROOT / 'submission.zip', 'w', compression=zipfile.ZIP_DEFLATED) as z:
            for p in paths + [ROOT / 'MANIFEST.json']:
                info = zipfile.ZipInfo(p.relative_to(ROOT).as_posix(), (1980, 1, 1, 0, 0, 0))
                info.compress_type = zipfile.ZIP_DEFLATED
                info.external_attr = 0o100644 << 16
                z.writestr(info, p.read_bytes())
        (ROOT / 'SHA256SUMS').write_text(sha((ROOT / 'submission.zip').read_bytes()) + '  submission.zip\n')
    assert (ROOT / 'MANIFEST.json').read_text() == manifest
    with zipfile.ZipFile(ROOT / 'submission.zip') as z:
        assert z.testzip() is None
        assert set(z.namelist()) == set(entries) | {'MANIFEST.json'}
        for name, record in entries.items():
            data = z.read(name)
            assert sha(data) == record['sha256'] and len(data) == record['bytes']
    assert (ROOT / 'SHA256SUMS').read_text().split()[0] == sha((ROOT / 'submission.zip').read_bytes())
    print(f'Archive verified: {len(entries)} source files plus manifest.')


if __name__ == '__main__':
    main()
