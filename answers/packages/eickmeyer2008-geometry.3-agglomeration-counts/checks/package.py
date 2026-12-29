#!/usr/bin/env python3
"""Create and verify a deterministic Palomar bundle, with complete source hashes."""
from pathlib import Path
import hashlib
import zipfile

ROOT = Path(__file__).resolve().parents[1]
EXCLUDED = {'palomar-submission.zip', 'SHA256SUMS'}
SKIP_PARTS = {'__pycache__', '.lake', 'render', '.git'}
SKIP_SUFFIXES = {'.aux', '.log', '.out', '.pyc', '.synctex.gz'}
files = sorted(p for p in ROOT.rglob('*') if p.is_file()
               and p.name not in EXCLUDED
               and not SKIP_PARTS.intersection(p.relative_to(ROOT).parts)
               and p.suffix not in SKIP_SUFFIXES)
manifest = ''.join(hashlib.sha256(p.read_bytes()).hexdigest() + '  ' +
                   p.relative_to(ROOT).as_posix() + '\n' for p in files)
(ROOT / 'SHA256SUMS').write_text(manifest)
files.append(ROOT / 'SHA256SUMS')
archive = ROOT / 'palomar-submission.zip'
with zipfile.ZipFile(archive, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
    for path in sorted(files):
        name = ROOT.name + '/' + path.relative_to(ROOT).as_posix()
        info = zipfile.ZipInfo(name, date_time=(2026, 11, 29, 0, 0, 0))
        info.compress_type = zipfile.ZIP_DEFLATED
        info.external_attr = (0o100644 << 16)
        z.writestr(info, path.read_bytes())
with zipfile.ZipFile(archive) as z:
    assert z.testzip() is None
    assert len(z.namelist()) == len(files)
    for line in manifest.splitlines():
        expected, name = line.split('  ', 1)
        actual = hashlib.sha256(z.read(ROOT.name + '/' + name)).hexdigest()
        assert expected == actual, name
print('PASS:', len(files), 'archived files, all manifest SHA-256 hashes verified')
print('Archive SHA-256:', hashlib.sha256(archive.read_bytes()).hexdigest())
