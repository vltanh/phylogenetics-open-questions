#!/usr/bin/env python3
"""Build and verify a deterministic, self-contained draft submission archive."""
from pathlib import Path
from hashlib import sha256
import json
import zipfile


BASE = Path(__file__).resolve().parents[1]
OUT = BASE / 'submission'
EXCLUDED = {'.git', '.lake', '__pycache__'}
SUFFIXES = {'.aux', '.log', '.out', '.pyc', '.synctex.gz'}
GENERATED = {'submission/submission.zip', 'submission/submission.sha256',
             'submission/manifest.json'}


def main():
    OUT.mkdir(exist_ok=True)
    paths = [p for p in sorted(BASE.rglob('*')) if p.is_file()
             and not any(part in EXCLUDED for part in p.relative_to(BASE).parts)
             and p.suffix not in SUFFIXES
             and p.relative_to(BASE).as_posix() not in GENERATED]
    entries = {p.relative_to(BASE).as_posix(): p.read_bytes() for p in paths}
    assert 'lean/palomar/PPMSubset/formalization.yaml' in entries
    assert 'docs/paper.pdf' in entries
    archive = OUT / 'submission.zip'
    with zipfile.ZipFile(archive, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for name, content in entries.items():
            info = zipfile.ZipInfo(name, (1980, 1, 1, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            z.writestr(info, content, compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    with zipfile.ZipFile(archive) as z:
        assert z.testzip() is None
        assert set(z.namelist()) == set(entries)
        for name in z.namelist():
            assert not name.startswith('/') and '..' not in Path(name).parts
            assert z.read(name) == entries[name]
    digest = sha256(archive.read_bytes()).hexdigest()
    (OUT / 'submission.sha256').write_text(digest + '  submission.zip\n')
    manifest = {
        'question': 'pradhan2018.2',
        'status': 'Partial',
        'proof_status': 'agent-reviewed complete draft; not compiled',
        'project_path': 'lean',
        'archive': 'submission.zip',
        'archive_sha256': digest,
        'archive_bytes': archive.stat().st_size,
        'files': [{'path': n, 'bytes': len(data), 'sha256': sha256(data).hexdigest()}
                  for n, data in entries.items()],
    }
    (OUT / 'manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
    print(json.dumps({k: v for k, v in manifest.items() if k != 'files'} |
                     {'file_count': len(entries)}, indent=2))


if __name__ == '__main__':
    main()
