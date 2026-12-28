#!/usr/bin/env python3
"""Check or build a deterministic distribution of the proofs, paper and programs."""
from pathlib import Path
import argparse
import hashlib
import json
import re
import zipfile

ROOT = Path(__file__).resolve().parents[1]
GENERATED = {'submission.zip', 'submission.zip.sha256', 'MANIFEST.json', 'MANIFEST.sha256'}
SKIP_PARTS = {'.git', '.lake', '__pycache__', 'rendered', 'tmp'}
SKIP_SUFFIXES = {'.pyc', '.aux', '.log', '.out', '.fls', '.fdb_latexmk', '.synctex.gz'}

def payload_files():
    return sorted(p for p in ROOT.rglob('*') if p.is_file()
                  and p.name not in GENERATED
                  and not any(x in SKIP_PARTS for x in p.relative_to(ROOT).parts)
                  and p.suffix not in SKIP_SUFFIXES)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--build', action='store_true')
    args = parser.parse_args()
    files = payload_files()
    required = ['README.md', 'docs/RESEARCH.md', 'SUBMISSION.md', 'docs/paper.tex',
                'docs/paper.pdf', 'checks/verify.py', 'lean/lakefile.toml', 'lean/lake-manifest.json',
                'lean/lean-toolchain']
    for path in required:
        if not (ROOT/path).is_file():
            raise SystemExit(f'Missing required deliverable: {path}')
    palomar = ROOT / 'lean/palomar/InversionMoments'
    config = json.loads((palomar / 'comparator.json').read_text())
    interfaces = []
    for module in ('Challenge', 'Solution'):
        source = (palomar / (module + '.lean')).read_text()
        if module == 'Solution' and re.search(r'\b(sorry|admit|axiom)\b', source):
            raise ValueError('The solution contains an unfinished proof or an axiom')
        signatures = re.findall(r'(?ms)^theorem (\w+)(.*?) := by', source)
        interfaces.append(signatures)
    assert interfaces[0] == interfaces[1], 'Challenge and Solution signatures differ'
    assert ['InversionMomentsChallenge.' + name for name, _ in interfaces[0]] == config['theorem_names']

    manifest = {
        'format': 1,
        'verification': 'See docs/REPORT.md for the mapping of the formal targets to the manuscript.',
        'files': [{'path': p.relative_to(ROOT).as_posix(), 'bytes': p.stat().st_size,
                   'sha256': hashlib.sha256(p.read_bytes()).hexdigest()} for p in files]}
    manifest_path = ROOT/'MANIFEST.json'
    contents = (json.dumps(manifest, indent=2, ensure_ascii=False)+'\n').encode()
    files.append(manifest_path)
    target = ROOT/'submission.zip'
    if args.build:
        manifest_path.write_bytes(contents)
        with zipfile.ZipFile(target, 'w') as archive:
            for path in sorted(files):
                info = zipfile.ZipInfo(path.relative_to(ROOT).as_posix())
                info.external_attr = 0o100644 << 16
                archive.writestr(info, path.read_bytes(), compress_type=zipfile.ZIP_DEFLATED,
                                 compresslevel=9)
    assert manifest_path.read_bytes() == contents
    with zipfile.ZipFile(target) as archive:
        assert archive.namelist() == [p.relative_to(ROOT).as_posix() for p in sorted(files)]
        for path in files:
            assert archive.read(path.relative_to(ROOT).as_posix()) == path.read_bytes()
    digest = hashlib.sha256(target.read_bytes()).hexdigest()
    print(digest, target.name)


if __name__ == '__main__':
    main()
