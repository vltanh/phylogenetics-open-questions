"""Build and verify a byte-reproducible Palomar source bundle."""
from __future__ import annotations
import hashlib
import json
import zipfile
from io import BytesIO
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'submission'


def payload():
    paths = [ROOT / 'README.md', ROOT / 'LICENSE', ROOT / '.gitignore']
    paths += sorted((ROOT / 'docs').glob('*.tex'))
    paths += sorted((ROOT / 'docs').glob('*.pdf'))
    paths += sorted((ROOT / 'docs').glob('*.md'))
    paths += sorted((ROOT / 'docs').glob('*.tsv'))
    paths += sorted((ROOT / 'checks').glob('*.py'))
    paths += sorted((ROOT / 'checks').glob('*.json'))
    paths += [p for p in sorted((ROOT / 'lean').rglob('*'))
              if p.is_file() and '.lake' not in p.parts]
    return {str(p.relative_to(ROOT)): p.read_bytes() for p in sorted(paths)}


def archive(data):
    stream = BytesIO()
    with zipfile.ZipFile(stream, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for name, content in sorted(data.items()):
            info = zipfile.ZipInfo(name, date_time=(2026, 11, 29, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            z.writestr(info, content)
    return stream.getvalue()


def main():
    OUT.mkdir(exist_ok=True)
    data = payload()
    manifest = '\n'.join(sorted(data)) + '\n'
    checksums = ''.join(f'{hashlib.sha256(content).hexdigest()}  {name}\n'
                        for name, content in sorted(data.items()))
    data['submission/MANIFEST.txt'] = manifest.encode()
    data['submission/SHA256SUMS'] = checksums.encode()
    first = archive(data)
    assert first == archive(data), 'archive is not reproducible'
    with zipfile.ZipFile(BytesIO(first)) as z:
        assert set(z.namelist()) == set(data)
        assert all(z.read(name) == content for name, content in data.items())
    name = 'degnan2013.1-unrooted-metric-density-palomar.zip'
    (OUT / name).write_bytes(first)
    (OUT / 'MANIFEST.txt').write_text(manifest)
    (OUT / 'SHA256SUMS').write_text(checksums)
    (OUT / (name + '.sha256')).write_text(hashlib.sha256(first).hexdigest() + '  ' + name + '\n')
    print(json.dumps({'status': 'passed', 'payload_files': len(data) - 2,
                      'archive_entries': len(data), 'bytes': len(first),
                      'sha256': hashlib.sha256(first).hexdigest(),
                      'byte_reproducible': True, 'archive_contents_match_sources': True}, indent=2))


if __name__ == '__main__':
    main()
