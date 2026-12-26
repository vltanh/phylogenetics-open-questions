#!/usr/bin/env python3
"""Verify the source manifest, submitted theorem inventory and local archive."""
from pathlib import Path
import hashlib
import zipfile

from audit import main as audit_sources
from package import files

ROOT = Path(__file__).resolve().parents[1]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    audit_sources()
    manifest = ROOT / 'SHA256SUMS'
    checks = {}
    for line in manifest.read_text().splitlines():
        expected, name = line.split('  ', 1)
        assert name not in checks, name
        checks[name] = expected
    actual = {p.relative_to(ROOT).as_posix(): p for p in files()}
    assert checks.keys() == actual.keys(), checks.keys() ^ actual.keys()
    for name, path in actual.items():
        assert digest(path) == checks[name], name
    archive = ROOT / 'submission.zip'
    checksum = ROOT / 'submission.zip.sha256'
    if archive.exists() or checksum.exists():
        expected, name = checksum.read_text().strip().split('  ', 1)
        assert name == archive.name and digest(archive) == expected
        with zipfile.ZipFile(archive) as package:
            entries = package.namelist()
            assert entries and len(entries) == len(set(entries))
            prefix = entries[0].partition('/')[0] + '/'
            assert prefix not in {'/', '../', './'}
            actual[manifest.name] = manifest
            assert set(entries) == {prefix + key for key in actual}
            for key, path in actual.items():
                assert package.read(prefix + key) == path.read_bytes(), key
    print('Source inventory, metadata and available archive passed.')


if __name__ == '__main__':
    main()
