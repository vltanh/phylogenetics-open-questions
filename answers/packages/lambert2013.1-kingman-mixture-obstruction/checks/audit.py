#!/usr/bin/env python3
"""Static package audit. This does not compile or typecheck Lean."""
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
PALOMAR = ROOT / 'lean/palomar/KingmanMixture'


def without_comments(s):
    # Nested Lean block comments plus line comments.
    out = []
    depth = 0
    i = 0
    while i < len(s):
        if s.startswith('/-', i):
            depth += 1
            i += 2
        elif depth and s.startswith('-/', i):
            depth -= 1
            i += 2
        elif not depth and s.startswith('--', i):
            j = s.find('\n', i)
            i = len(s) if j < 0 else j
        else:
            if not depth:
                out.append(s[i])
            i += 1
    assert depth == 0, 'unclosed comment'
    return ''.join(out)


def signature(s, name):
    a = s.index('theorem ' + name + ' ')
    b = s.index(' := by', a)
    return re.sub(r'\s+', ' ', s[a:b]).strip()


def main():
    lean_files = list((ROOT / 'lean/KingmanMixture').glob('*.lean')) + [PALOMAR / 'Solution.lean']
    forbidden = re.compile(r'\b(sorry|admit|axiom|native_decide|unsafe)\b')
    for p in lean_files:
        assert not forbidden.search(without_comments(p.read_text())), p
    cfg = json.loads((PALOMAR / 'comparator.json').read_text())
    challenge = (PALOMAR / 'Challenge.lean').read_text()
    solution = (PALOMAR / 'Solution.lean').read_text()
    library = '\n'.join(p.read_text() for p in (ROOT / 'lean/KingmanMixture').glob('*.lean'))
    for full in cfg['theorem_names']:
        name = full.split('.')[-1]
        assert signature(challenge, name) == signature(solution, name), name
        assert signature(challenge, name) == signature(library, name), name
    assert len(re.findall(r'\bsorry\b', without_comments(challenge))) == len(cfg['theorem_names'])
    for p in ['README.md', 'docs/paper.tex', 'lean/lakefile.toml', 'lean/lean-toolchain',
              'lean/scripts/Audit.lean', 'lean/palomar/KingmanMixture/formalization.yaml']:
        assert (ROOT / p).is_file(), p
    print(f'PASS: {len(lean_files)} solution/library Lean files; no proof holes or custom axioms.')
    print(f'PASS: {len(cfg["theorem_names"])} exact Challenge/Solution/library statement matches.')
    print('PASS: source/package audit. Lean and Comparator use separate commands.')


if __name__ == '__main__':
    main()
