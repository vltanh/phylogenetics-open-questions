#!/usr/bin/env python3
"""Generate/check independent Palomar statements and canonical-proof wrappers.

This is text synchronization, not Lean elaboration or theorem verification.
"""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
FILES = ['Algebra.lean', 'Secant.lean', 'Monotonicity.lean', 'Main.lean']


def definitions():
    text = (ROOT / 'RateVariation' / 'Defs.lean').read_text()
    body = text.split('-- BEGIN SHARED DEFINITIONS\n', 1)[1].split('-- END SHARED DEFINITIONS', 1)[0]
    secant = (ROOT / 'RateVariation' / 'Secant.lean').read_text()
    scalar = re.search(r'noncomputable def entropySecant\b.*?(?=\n\n)', secant, re.S).group(0)
    return body + '\nnamespace RateVariation\n' + scalar + '\nend RateVariation\n'


def binders(header):
    """All leading binder identifiers, including implicit binders, for @ calls."""
    suffix = re.sub(r'^theorem\s+\w+\s*', '', header)
    out = []
    while suffix.lstrip().startswith(('(', '{')):
        suffix = suffix.lstrip()
        opening = suffix[0]
        stack = [')' if opening == '(' else '}']
        i = 1
        while stack:
            c = suffix[i]
            if c in '({[':
                stack.append({'(': ')', '{': '}', '[': ']'}[c])
            elif c == stack[-1]:
                stack.pop()
            i += 1
        names = suffix[1:i-1].split(':', 1)[0].split()
        out.extend(names)
        suffix = suffix[i:]
    return out


def targets():
    out = []
    for filename in FILES:
        text = (ROOT / 'RateVariation' / filename).read_text()
        for match in re.finditer(r'^theorem\s+(\w+)\b.*? := by', text, re.M | re.S):
            header = match.group(0).rsplit(' := by', 1)[0]
            out.append((match.group(1), header, binders(header), filename))
    # The three secant results use proof terms rather than `:= by` for the last.
    secant = (ROOT / 'RateVariation' / 'Secant.lean').read_text()
    match = re.search(r'^theorem entropySecant_strict\b.*? :=\n', secant, re.M | re.S)
    if match and not any(x[0] == 'entropySecant_strict' for x in out):
        header = match.group(0).rsplit(' :=', 1)[0]
        index = next(i for i, x in enumerate(out) if x[0] == 'entropySecant_one_mono') + 1
        out.insert(index, ('entropySecant_strict', header, binders(header), 'Secant.lean'))
    return out


def expected():
    items = targets()
    header = 'module\n\npublic import Mathlib\n\n@[expose] public section\n\nnoncomputable section\n\n'
    challenge = header + '-- BEGIN COPIED DEFINITIONS\n' + definitions() + '-- END COPIED DEFINITIONS\n\n'
    challenge += 'namespace RateVariationChallenge\nopen RateVariation Set\n\n'
    solution = 'module\n\npublic import RateVariation.Main\n\n@[expose] public section\n\nnoncomputable section\n'
    solution += '\nnamespace RateVariationChallenge\nopen RateVariation Set\n\n'
    for name, statement, args, _ in items:
        challenge += statement + ' := by\n  sorry\n\n'
        solution += statement + ' := by\n  exact @RateVariation.' + name
        if args:
            solution += ' ' + ' '.join(args)
        solution += '\n\n'
    challenge += 'end RateVariationChallenge\n'
    solution += 'end RateVariationChallenge\n'
    config = {'challenge_module': 'RateVariation.Challenge', 'solution_module': 'RateVariation.Solution',
              'theorem_names': ['RateVariationChallenge.' + x[0] for x in items],
              'definition_names': [], 'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
              'enable_nanoda': True}
    audit = 'import RateVariation.Main\n\n' + '\n'.join('#print axioms RateVariation.' + x[0] for x in items) + '\n'
    return {'palomar/RateVariation/Challenge.lean': challenge,
            'palomar/RateVariation/Solution.lean': solution,
            'palomar/RateVariation/comparator.json': json.dumps(config, indent=2) + '\n',
            'targets.json': json.dumps([x[0] for x in items], indent=2) + '\n',
            'scripts/Audit.lean': audit}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    for name, content in expected().items():
        path = ROOT / name
        if args.write:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content)
        else:
            assert path.read_text() == content, f'source synchronization mismatch: {name}'
    for path in (ROOT / 'RateVariation').glob('*.lean'):
        # Strip comments before checking intentional mentions of verification boundaries.
        text = re.sub(r'/\-.*?\-/', '', path.read_text(), flags=re.S)
        text = re.sub(r'--[^\n]*', '', text)
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|implemented_by|native_decide)\b', text), path
    print(f'PASS: {len(targets())} independent signatures, copied definitions, canonical wrappers; '
          'no development proof holes. Lean remains uncompiled.')


if __name__ == '__main__':
    main()
