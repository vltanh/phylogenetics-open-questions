#!/usr/bin/env python3
"""Generate/check a definition-identical independent Palomar proof replay.

This script is a source consistency check, not Lean elaboration or verification.
It exports every library theorem, including all manuscript proof ingredients.
"""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
LIB = ROOT / 'CompressedDCT'
DEST = ROOT / 'palomar' / 'CompressedDCT'

def without_imports(source):
    return re.sub(r'^import [^\n]+\n', '', source, flags=re.M).strip() + '\n'

def ordered_modules():
    files = {p.stem: p for p in LIB.glob('*.lean')}
    ordered, seen, active = [], set(), set()
    def visit(name):
        if name in seen:
            return
        assert name not in active, f'import cycle: {name}'
        active.add(name)
        source = files[name].read_text()
        for dependency in re.findall(r'^import CompressedDCT\.(\w+)', source, re.M):
            visit(dependency)
        active.remove(name)
        seen.add(name)
        ordered.append((name, source))
    visit('Defs')
    for name in sorted(files):
        visit(name)
    return ordered

def signatures(modules):
    targets = []
    for module, source in modules:
        for match in re.finditer(r'^theorem (\w+)\b', source, re.M):
            end = source.index(':=', match.start())
            signature = source[match.start():end].rstrip()
            targets.append((module, match.group(1), signature))
    assert len({name for _, name, _ in targets}) == len(targets)
    return targets

def strip_comments(source):
    # Sources have balanced Lean block comments; handle nesting explicitly.
    depth, out, i = 0, [], 0
    while i < len(source):
        if source.startswith('/-', i):
            depth += 1; i += 2
        elif depth and source.startswith('-/', i):
            depth -= 1; i += 2
        elif not depth and source.startswith('--', i):
            i = source.find('\n', i)
            if i < 0: break
        elif depth:
            i += 1
        else:
            out.append(source[i]); i += 1
    assert not depth, 'unclosed Lean block comment'
    return ''.join(out)

def generated():
    modules = ordered_modules()
    targets = signatures(modules)
    definitions = without_imports(dict(modules)['Defs'])
    challenge = ('import Mathlib\n\n'
        '/-! Independent challenge. Only target proofs below are placeholders.\n'
        'The canonical raw-tree and script definitions are copied verbatim. -/\n\n'
        + definitions + '\nnamespace CompressedDCT\n\n'
        + '\n\n'.join(signature + ' := by\n  sorry' for _, _, signature in targets)
        + '\n\nend CompressedDCT\n')
    solution = ('import Mathlib\n\n'
        '/-! Standalone proof replay: no Challenge or library import.\n'
        'Generated from the same definitions and all source-reviewed proof modules.\n'
        'Execution evidence is recorded in VERIFICATION.md; generation checks source consistency. -/\n\n'
        + '\n'.join(f'/- Source module: {module}.lean -/\n'
            + without_imports(source) for module, source in modules))
    names = ['CompressedDCT.' + name for _, name, _ in targets]
    comparator = {
        'challenge_module': 'CompressedDCT.Challenge',
        'solution_module': 'CompressedDCT.Solution',
        'theorem_names': names,
        'definition_names': [],
        'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
        'enable_nanoda': True,
    }
    audit = ('\n'.join('import CompressedDCT.' + module for module, _ in modules)
        + '\n\n/-! Target axiom queries; enforcing full audits are in FullAudit.lean and FullSolutionAudit.lean. -/\n\n'
        + '\n'.join('#print axioms ' + name for name in names) + '\n')
    for module, source in modules:
        assert not re.search(r'\b(sorry|admit|axiom)\b', strip_comments(source)), module
    assert not re.search(r'\b(sorry|admit|axiom)\b', strip_comments(solution))
    assert len(re.findall(r'\bsorry\b', strip_comments(challenge))) == len(targets)
    assert 'import CompressedDCT' not in challenge + solution
    return {
        DEST / 'Challenge.lean': challenge,
        DEST / 'Solution.lean': solution,
        DEST / 'comparator.json': json.dumps(comparator, indent=2) + '\n',
        ROOT / 'scripts' / 'Audit.lean': audit,
    }, len(modules), len(targets)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    files, module_count, target_count = generated()
    for path, text in files.items():
        if args.check:
            assert path.read_text() == text, f'out of sync: {path.relative_to(ROOT)}'
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
    print(f'{module_count} canonical modules; {target_count} independent theorem targets; '
          'definitions, signatures and full proof replay agree; no library/Solution holes')

if __name__ == '__main__':
    main()
