#!/usr/bin/env python3
"""Build and byte-check the deterministic standalone source archive."""
from pathlib import Path
import hashlib
import json
import re
import zipfile

ROOT = Path(__file__).resolve().parents[1]
GENERATED = {'submission.zip', 'submission.zip.sha256', 'MANIFEST.json'}
SKIP_PARTS = {'.git', '.lake', '__pycache__', 'rendered', 'tmp'}
SKIP_SUFFIXES = {'.pyc', '.aux', '.log', '.out', '.fls', '.fdb_latexmk', '.synctex.gz'}

def payload_files():
    return sorted(p for p in ROOT.rglob('*') if p.is_file()
                  and p.name not in GENERATED
                  and not any(x in SKIP_PARTS for x in p.relative_to(ROOT).parts)
                  and p.suffix not in SKIP_SUFFIXES)

files = payload_files()
required = ['README.md', 'docs/RESEARCH.md', 'SUBMISSION.md', 'docs/paper.tex',
            'docs/paper.pdf', 'checks/verify.py', 'lean/lakefile.toml', 'lean/lake-manifest.json',
            'lean/lean-toolchain']
for path in required:
    if not (ROOT/path).is_file():
        raise SystemExit(f'Missing required deliverable: {path}')
palomar = ROOT / 'lean/palomar/BiasedDepthMoments'
config = json.loads((palomar / 'comparator.json').read_text())
challenge = (palomar / 'Challenge.lean').read_text()
proofs = (ROOT / 'lean/BiasedDepthMoments/Main.lean').read_text()
pattern = r'(?ms)^theorem (\w+)(.*?) := by'
statements = re.findall(pattern, challenge)
assert statements == re.findall(pattern, proofs), 'Challenge and proof signatures differ'
assert ['BiasedDepthMoments.' + name for name, _ in statements] == config['theorem_names']
assert (palomar / 'Solution.lean').read_text().split().count('BiasedDepthMoments.Main') == 1

manifest = {'format':1, 'verification':'Pinned Lean and Comparator interface',
            'files':[{'path':p.relative_to(ROOT).as_posix(), 'bytes':p.stat().st_size,
                      'sha256':hashlib.sha256(p.read_bytes()).hexdigest()}
                     for p in files]}
manifest_path = ROOT/'MANIFEST.json'
manifest_path.write_text(json.dumps(manifest, indent=2, ensure_ascii=False)+'\n')
files.append(manifest_path)
with zipfile.ZipFile(ROOT/'submission.zip', 'w', zipfile.ZIP_DEFLATED,
                     compresslevel=9) as archive:
    for path in sorted(files):
        info = zipfile.ZipInfo(path.relative_to(ROOT).as_posix(), (2026,12,3,0,0,0))
        info.compress_type = zipfile.ZIP_DEFLATED
        info.external_attr = 0o100644 << 16
        archive.writestr(info, path.read_bytes(), compress_type=zipfile.ZIP_DEFLATED,
                         compresslevel=9)
digest = hashlib.sha256((ROOT/'submission.zip').read_bytes()).hexdigest()
(ROOT/'submission.zip.sha256').write_text(digest+'  submission.zip\n')
with zipfile.ZipFile(ROOT/'submission.zip') as archive:
    assert archive.testzip() is None
    for f in manifest['files']:
        assert hashlib.sha256(archive.read(f['path'])).hexdigest() == f['sha256']
print(f'PASS: {len(files)} archive entries, all payload hashes verified; SHA-256 {digest}')
