#!/usr/bin/env python3
"""Create a deterministic complete source bundle, excluding transient outputs."""
from hashlib import sha256
import importlib.util
import json
from pathlib import Path
import zipfile

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / 'submission'


def main():
    spec = importlib.util.spec_from_file_location('indel_audit', Path(__file__).with_name('audit.py'))
    audit = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(audit)
    audit.main()
    OUT.mkdir(exist_ok=True)
    paths = []
    for path in ROOT.rglob('*'):
        if not path.is_file():
            continue
        rel = path.relative_to(ROOT)
        if any(x in rel.parts for x in ('submission', '.lake', '__pycache__')):
            continue
        if path.suffix in ('.aux', '.log', '.out', '.toc', '.pyc', '.fls', '.fdb_latexmk'):
            continue
        paths.append(path)
    paths.sort(key=lambda x: x.relative_to(ROOT).as_posix())
    manifest = {path.relative_to(ROOT).as_posix(): sha256(path.read_bytes()).hexdigest() for path in paths}
    archive = OUT / 'indel-moments-palomar.zip'
    with zipfile.ZipFile(archive, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for path in paths:
            info = zipfile.ZipInfo(ROOT.name+'/'+path.relative_to(ROOT).as_posix(), (2026,11,29,0,0,0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            z.writestr(info, path.read_bytes())
        info = zipfile.ZipInfo(ROOT.name+'/SOURCE_MANIFEST.json', (2026,11,29,0,0,0))
        info.compress_type = zipfile.ZIP_DEFLATED
        info.external_attr = 0o100644 << 16
        z.writestr(info, json.dumps(manifest, indent=2)+'\n')
    with zipfile.ZipFile(archive, 'r') as z:
        for path in paths:
            name = ROOT.name+'/'+path.relative_to(ROOT).as_posix()
            if z.read(name) != path.read_bytes():
                raise RuntimeError('Archive differs from source: '+name)
    (OUT/'SOURCE_MANIFEST.json').write_text(json.dumps(manifest, indent=2)+'\n')
    digest = sha256(archive.read_bytes()).hexdigest()
    (OUT/'SHA256SUMS').write_text(f'{digest}  {archive.name}\n')
    print(json.dumps(dict(archive=str(archive), files=len(paths), sha256=digest,
                         archive_source_comparison='byte-for-byte PASS'), indent=2))


if __name__ == '__main__':
    main()
