"""Build or check the reproducible source archive and hash manifests."""

from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED
import argparse
import json

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'submission'
ARCHIVE = OUT / 'source.zip'


def payload():
    files = {}
    for p in sorted(ROOT.rglob('*')):
        rel = p.relative_to(ROOT)
        if rel.as_posix() == "MANIFEST.sha256" or set(rel.parts).intersection({'.lake', '.git', 'submission', '__pycache__'}):
            continue
        if p.is_file() and p.suffix not in {'.aux', '.log', '.out', '.fls', '.pyc', '.fdb_latexmk'}:
            files[rel.as_posix()] = p.read_bytes()
    return files


def digest(data):
    return sha256(data).hexdigest()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--build', action='store_true')
    args = parser.parse_args()
    source = payload()
    lean = ROOT / 'lean'
    files = [{'path': key, 'bytes': len(data), 'sha256': digest(data)} for key, data in source.items()]

    def check(name, body):
        path = OUT / name
        if args.build:
            path.write_bytes(body.encode())
        assert path.read_bytes() == body.encode(), name

    if args.build:
        OUT.mkdir(exist_ok=True)
        with ZipFile(ARCHIVE, 'w') as archive:
            for name, data in source.items():
                entry = ZipInfo(name)
                entry.external_attr = 0o100644 << 16
                archive.writestr(entry, data, compress_type=ZIP_DEFLATED)
    with ZipFile(ARCHIVE) as archive:
        assert archive.namelist() == list(source)
        for name, data in source.items():
            assert archive.read(name) == data, name
    check('source-files.sha256', ''.join(f"{f['sha256']}  {f['path']}\n" for f in files))
    dependencies = json.loads((lean / 'lake-manifest.json').read_text())['packages']
    info = {
        'question_id': 'cummings2026.1',
        'result_status': 'Partial',
        'repository': 'vltanh/phylogenetics-open-questions',
        'project_path': 'lean',
        'metadata_path': 'lean/formalization.yaml',
        'comparator_path': 'lean/palomar/TwoCycleChains/comparator.json',
        'paper_path': 'docs/paper.pdf',
        'lean_toolchain': (lean / 'lean-toolchain').read_text().strip(),
        'mathlib_revision': next(d['rev'] for d in dependencies if d['name'] == 'mathlib'),
        'archive': {'path': ARCHIVE.name, 'bytes': ARCHIVE.stat().st_size,
                    'sha256': digest(ARCHIVE.read_bytes())},
        'source_files': files,
    }
    check('manifest.json', json.dumps(info, indent=2)+'\n')
    entries = ['README.md', 'manifest.json', 'source-files.sha256', ARCHIVE.name, 'verification.json']
    check('SHA256SUMS', ''.join(f'{digest((OUT / key).read_bytes())}  {key}\n' for key in entries))
    print(info['archive']['sha256'], ARCHIVE.name)


if __name__ == '__main__':
    main()
