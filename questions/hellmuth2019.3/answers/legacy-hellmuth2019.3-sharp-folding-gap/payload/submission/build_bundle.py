#!/usr/bin/env python3
"""Build a reproducible source submission archive; no Lean invocation."""
from pathlib import Path
import hashlib
import json
import zipfile

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'submission'


def selected():
    for name in ['README.md', 'LICENSE', '.gitignore']:
        yield ROOT/name
    for folder in ['lean', 'checks']:
        for p in sorted((ROOT/folder).rglob('*')):
            if p.is_file() and '.lake' not in p.parts and '__pycache__' not in p.parts:
                yield p
    yield ROOT/'docs/paper.tex'
    yield ROOT/'docs/paper.pdf'
    yield OUT/'README.md'
    yield OUT/'build_bundle.py'


def main():
    files = sorted(selected(), key=lambda p: str(p.relative_to(ROOT)))
    manifest = {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in files}
    (OUT/'bundle_manifest.json').write_text(json.dumps(manifest, indent=2)+'\n')
    files.append(OUT/'bundle_manifest.json')
    archive = OUT/'palomar-submission.zip'
    with zipfile.ZipFile(archive, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for p in files:
            entry = zipfile.ZipInfo(str(p.relative_to(ROOT)), date_time=(2026, 11, 29, 12, 0, 0))
            entry.compress_type = zipfile.ZIP_DEFLATED
            entry.external_attr = 0o644 << 16
            z.writestr(entry, p.read_bytes())
    with zipfile.ZipFile(archive) as z:
        assert z.testzip() is None
        assert set(z.namelist()) == set(manifest) | {'submission/bundle_manifest.json'}
        for name, digest in manifest.items():
            assert hashlib.sha256(z.read(name)).hexdigest() == digest
    digest = hashlib.sha256(archive.read_bytes()).hexdigest()
    (OUT/'SHA256SUMS').write_text(f'{digest}  palomar-submission.zip\n')
    print(json.dumps({'status':'passed','files':len(files),'bytes':archive.stat().st_size,'sha256':digest}))


if __name__ == '__main__':
    main()
