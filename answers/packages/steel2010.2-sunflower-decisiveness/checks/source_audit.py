#!/usr/bin/env python3
"""Static packaging audit only. This does not elaborate or verify Lean proofs."""
import json
import re
import runpy
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / 'lean'


def strip_comments(text):
    text = re.sub(r'/\-.*?\-/', '', text, flags=re.S)
    return re.sub(r'--[^\n]*', '', text)


def main():
    generator = runpy.run_path(str(LEAN / 'scripts/generate_targets.py'))
    for relative, expected in generator['generated']().items():
        assert (LEAN / relative).read_text() == expected, relative
    paths = [LEAN / 'Sunflower/Defs.lean', LEAN / 'Sunflower/Main.lean',
             LEAN / 'palomar/Sunflower/Solution.lean']
    for path in paths:
        source = strip_comments(path.read_text())
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b', source), path
    challenge = (LEAN / 'palomar/Sunflower/Challenge.lean').read_text()
    assert re.findall(r'^import\s+(.+)$', challenge, re.M) == ['Mathlib']
    targets = json.loads((LEAN / 'palomar/Sunflower/comparator.json').read_text())
    names = targets['theorem_names']
    assert len(names) == 25 and len(set(names)) == len(names)
    assert len(re.findall(r'^  sorry$', challenge, re.M)) == len(names)
    metadata = (LEAN / 'palomar/Sunflower/formalization.yaml').read_text()
    assert re.search(r"^version: ['\"]?v0\.4['\"]?$", metadata, re.M) and 'compilation: passed' in metadata
    for name in names:
        assert name in metadata, f'{name} missing from alignment metadata'
    assert (LEAN / 'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.37.0-rc1'
    manifest = json.loads((LEAN / 'lake-manifest.json').read_text())
    assert manifest['name'] == 'Sunflower'
    mathlib = next(p for p in manifest['packages'] if p['name'] == 'mathlib')
    assert mathlib['rev'] == '31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
    for name in ('LICENSE', 'README.md', 'docs/paper.tex', 'docs/paper.pdf',
                 'docs/theorem-map.md', 'docs/verification.md', 'docs/research-ledger.md'):
        assert (ROOT / name).is_file(), name
    print(f'PASS: {len(names)} complete targets; no source proof holes/custom axioms; pins and package inventory match.')
    print('Scope: this script checks source consistency; recorded build and kernel results are in checks/build-repair-verification.json.')


if __name__ == '__main__':
    main()
