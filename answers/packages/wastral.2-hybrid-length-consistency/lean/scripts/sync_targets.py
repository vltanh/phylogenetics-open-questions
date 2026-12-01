#!/usr/bin/env python3
"""Regenerate independent Palomar interfaces and check the static boundary.

This does not elaborate Lean or run either kernel. Challenge declarations
intentionally contain the only admitted target placeholders in the package.
"""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
NAME = 'HybridConsistency'
MODULES = ['Histories', 'Tilt', 'Channel', 'Examples', 'Global', 'Density', 'Weighting', 'WeightRegion']

def declarations():
    result = []
    for module in MODULES:
        text = (ROOT / NAME / (module + '.lean')).read_text()
        for m in re.finditer(r'(?ms)^theorem (\w+)(.*?) := by\n', text):
            result.append((m.group(1), 'theorem ' + m.group(1) + m.group(2), module))
    return result

def parameters(header):
    # Only top-level theorem binders, before the result colon.
    pos = len('theorem ') + len(header.split()[1])
    result = []
    while pos < len(header):
        while pos < len(header) and header[pos].isspace():
            pos += 1
        if pos == len(header) or header[pos] == ':':
            break
        first = header[pos]
        if first not in '({[':
            raise ValueError(header[pos:])
        closing = {'(': ')', '{': '}', '[': ']'}[first]
        start = pos
        stack = [closing]
        pos += 1
        while stack:
            ch = header[pos]
            if ch in '({[':
                stack.append({'(': ')', '{': '}', '[': ']'}[ch])
            elif ch == stack[-1]:
                stack.pop()
            pos += 1
        if first != '[':
            bind = header[start+1:pos-1]
            result.extend(bind.split(':', 1)[0].split())
    return result

def contents():
    defs = (ROOT / NAME / 'Defs.lean').read_text()
    shared = defs.split('-- BEGIN SHARED DEFINITIONS\n', 1)[1].split('-- END SHARED DEFINITIONS', 1)[0]
    common = '\nnamespace HybridConsistencyChallenge\n\nopen HybridConsistency\nopen MeasureTheory\nopen scoped BigOperators\n\n'
    ch = 'module\n\npublic import Mathlib\n\n@[expose] public section\n\n' + shared + common
    sol = 'module\n\npublic import HybridConsistency.Main\n\n@[expose] public section\n' + common
    rows = declarations()
    for name, header, module in rows:
        ch += header + ' := by\n  sorry\n\n'
        args = ''.join(' (' + x + ' := ' + x + ')' for x in parameters(header))
        sol += header + ' := by\n  exact HybridConsistency.' + name + args + '\n\n'
    ch += 'end HybridConsistencyChallenge\n'
    sol += 'end HybridConsistencyChallenge\n'
    cfg = {
        'challenge_module': NAME + '.Challenge',
        'solution_module': NAME + '.Solution',
        'theorem_names': ['HybridConsistencyChallenge.' + name for name, _, _ in rows],
        'definition_names': [],
        'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
        'enable_nanoda': True,
    }
    audit = 'module\n\npublic import HybridConsistency.Main\n\n'
    audit += '\n'.join('#print axioms HybridConsistency.' + name for name, _, _ in rows) + '\n'
    return {'Challenge.lean': ch, 'Solution.lean': sol,
            'comparator.json': json.dumps(cfg, indent=2) + '\n'}, audit, rows

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    out, audit, rows = contents()
    directory = ROOT / 'palomar' / NAME
    directory.mkdir(parents=True, exist_ok=True)
    for name, text in out.items():
        path = directory / name
        if args.check:
            assert path.read_text() == text, f'stale interface: {path}'
        else:
            path.write_text(text)
    auditpath = ROOT / 'scripts' / 'Audit.lean'
    if args.check:
        assert auditpath.read_text() == audit
    else:
        auditpath.write_text(audit)
    for path in ROOT.rglob('*.lean'):
        if '.lake' in path.parts:
            continue
        text = path.read_text()
        assert text.splitlines()[0] == 'module', path
        if path.name != 'Challenge.lean':
            assert not re.search(r'\b(sorry|admit)\b|^\s*(axiom|constant)\b', text, re.M), path
    challenge = out['Challenge.lean']
    assert len(challenge.splitlines()) <= 1000
    assert len(challenge.encode()) <= 100 * 1024
    report = {
        'targets': len(rows), 'source_headers_match': True,
        'challenge_definitions_match': True, 'proof_admissions': 0,
        'custom_axiom_declarations': 0, 'module_first': True,
        'challenge_lines': len(challenge.splitlines()),
        'challenge_bytes': len(challenge.encode()),
        'lean_compilation': 'not run', 'kernel_verification': 'not run',
    }
    print(json.dumps(report, indent=2))

if __name__ == '__main__':
    main()
