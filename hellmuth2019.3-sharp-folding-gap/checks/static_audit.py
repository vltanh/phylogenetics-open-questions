#!/usr/bin/env python3
"""Deterministic source/package checks. This does not invoke or emulate Lean."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / 'lean'
NAMES = ['terminal_factor', 'sharp_terminal_gap']


def no_comments(s):
    s = re.sub(r'/\-.*?\-/', '', s, flags=re.S)
    return re.sub(r'--[^\n]*', '', s)


def header(s, name):
    start = s.index('theorem ' + name)
    return s[start:s.index(' := by', start)]


def main():
    subprocess.run([sys.executable, str(LEAN/'scripts/sync_challenge_defs.py'), '--check'], check=True)
    library = sorted((LEAN/'FoldingGap').glob('*.lean'))
    solution = LEAN/'palomar/FoldingGap/Solution.lean'
    challenge = LEAN/'palomar/FoldingGap/Challenge.lean'
    for p in library + [solution]:
        code = no_comments(p.read_text())
        assert not re.search(r'\b(sorry|admit|native_decide)\b', code), p
        assert not re.search(r'^\s*(axiom|opaque)\b', code, re.M), p
    assert len(re.findall(r'\bsorry\b', no_comments(challenge.read_text()))) == len(NAMES)
    assert 'import FoldingGap.' not in challenge.read_text()
    main_text = (LEAN/'FoldingGap/Main.lean').read_text()
    for name in NAMES:
        assert header(main_text, name) == header(challenge.read_text(), name)
        assert header(main_text, name) == header(solution.read_text(), name)
    config = json.loads((LEAN/'palomar/FoldingGap/comparator.json').read_text())
    assert config['theorem_names'] == ['FoldingGapChallenge.'+n for n in NAMES]
    assert config['permitted_axioms'] == ['propext', 'Quot.sound', 'Classical.choice']
    assert (LEAN/'formalization.yaml').read_bytes() == (LEAN/'palomar/FoldingGap/formalization.yaml').read_bytes()
    assert (LEAN/'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.37.0-rc1'
    manifest = json.loads((LEAN/'lake-manifest.json').read_text())
    mathlib = [p for p in manifest['packages'] if p['name'] == 'mathlib']
    assert len(mathlib) == 1 and mathlib[0]['rev'] == '31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
    results = json.loads((ROOT/'checks/results.json').read_text())
    assert results['status'] == 'passed' and results['species_range'] == [3, 15]
    assert (ROOT/'docs/paper.pdf').read_bytes().startswith(b'%PDF-')
    assert '29 November 2026' in (ROOT/'docs/paper.tex').read_text()
    report = {
        'status': 'passed',
        'scope': 'static source, header, metadata-mirror and package checks only',
        'library_modules': len(library),
        'library_and_solution_proof_holes': 0,
        'challenge_placeholders': len(NAMES),
        'shared_definitions': 'byte-identical',
        'main_challenge_solution_statement_headers': 'byte-identical',
        'lean_compilation': 'not run',
        'comparator': 'not run',
        'nanoda': 'not run',
        'kernel_axiom_audit': 'not run',
        'lean_source_sha256': {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                               for p in library + [challenge, solution]},
    }
    (ROOT/'checks/static_audit.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k != 'lean_source_sha256'}))


if __name__ == '__main__':
    main()
