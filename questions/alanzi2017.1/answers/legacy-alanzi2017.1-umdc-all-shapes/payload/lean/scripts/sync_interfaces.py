"""Generate/check independent Palomar statements without executing Lean."""

import argparse
import json
from pathlib import Path
import re

LEAN = Path(__file__).resolve().parents[1]
TARGETS = json.loads((LEAN / 'scripts/targets.json').read_text())
BEGIN = '-- BEGIN SHARED DEFINITIONS'
END = '-- END SHARED DEFINITIONS'


def strip_comments(text):
    """Strip nested Lean block comments and line comments for admission checks."""
    out = []
    i = 0
    depth = 0
    while i < len(text):
        if text.startswith('/-', i):
            depth += 1
            i += 2
        elif depth and text.startswith('-/', i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif text.startswith('--', i):
            end = text.find('\n', i)
            i = len(text) if end == -1 else end
        else:
            out.append(text[i])
            i += 1
    assert depth == 0, 'Unclosed Lean block comment'
    return ''.join(out)


def statement(target):
    text = (LEAN / 'UMDCBias' / (target['file'] + '.lean')).read_text()
    short_name = target['name'].rsplit('.', 1)[-1]
    matches = list(re.finditer(r'^(?:theorem|lemma) ' + re.escape(short_name) + r'\b',
                              text, flags=re.M))
    assert len(matches) == 1, target['name']
    header = text[matches[0].start():].split(':=', 1)[0].rstrip()
    # Only the declaration name changes; its complete binder/type text is copied.
    header = re.sub(r'^(?:theorem|lemma) ' + re.escape(short_name) + r'\b',
                    'theorem ' + target['name'], header, count=1)
    return header


def explicit_binders(header):
    """Read outer explicit binder names; ignore implicit and instance binders.

    This checks wrapper argument order without claiming to parse/elaborate Lean.
    The selected headers use only ordinary named binders, asserted below.
    """
    text = strip_comments(header)
    text = re.sub(r'^theorem\s+\S+\s*', '', text, count=1)
    names = []
    pairs = {'(': ')', '{': '}', '[': ']'}
    i = 0
    while i < len(text):
        while i < len(text) and text[i].isspace():
            i += 1
        if i == len(text) or text[i] == ':':
            break
        opener = text[i]
        assert opener in pairs, f'Unsupported header binder: {text[i:i+40]}'
        stack = [pairs[opener]]
        start = i + 1
        i += 1
        while stack:
            assert i < len(text), 'Unbalanced statement header'
            char = text[i]
            if char in pairs:
                stack.append(pairs[char])
            elif char == stack[-1]:
                stack.pop()
            i += 1
        if opener == '(':
            binder = text[start:i-1]
            assert ':' in binder, f'Unnamed explicit binder: {binder}'
            names.extend(binder.split(':', 1)[0].split())
    return names


def outputs():
    defs = (LEAN / 'UMDCBias/Defs.lean').read_text()
    assert defs.startswith('import Mathlib\n')
    shared = defs.removeprefix('import Mathlib\n')
    assert not re.search(r'^import ', shared, flags=re.M)
    prefix = '''open scoped BigOperators Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter
open UMDCBias UMDCBias.Tree

namespace UMDCBiasChallenge

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

'''
    challenge = 'import Mathlib\n\n' + BEGIN + '\n' + shared + END + '\n\n' + prefix
    solution = 'import UMDCBias.Statistics\nimport UMDCBias.Shapes\nimport UMDCBias.FiveClassification\n\n' + prefix
    for target in TARGETS:
        header = statement(target)
        assert target['args'].split() == explicit_binders(header), (
            target['name'], target['args'], explicit_binders(header))
        challenge += header + ' := by\n  sorry\n\n'
        solution += header + ' := by\n  exact UMDCBias.' + target['name']
        if target['args']:
            solution += ' ' + target['args']
        solution += '\n\n'
    challenge += 'end UMDCBiasChallenge\n'
    solution += 'end UMDCBiasChallenge\n'
    audit = 'import UMDCBias.Statistics\nimport UMDCBias.Shapes\nimport UMDCBias.FiveClassification\n\n'
    audit += ''.join('#print axioms UMDCBias.' + t['name'] + '\n' for t in TARGETS)
    comparator = {
        'challenge_module': 'UMDCBias.Challenge',
        'solution_module': 'UMDCBias.Solution',
        'theorem_names': ['UMDCBiasChallenge.' + t['name'] for t in TARGETS],
        'definition_names': [],
        'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
        'enable_nanoda': True,
    }
    return {
        LEAN / 'palomar/UMDCBias/Challenge.lean': challenge,
        LEAN / 'palomar/UMDCBias/Solution.lean': solution,
        LEAN / 'palomar/UMDCBias/comparator.json': json.dumps(comparator, indent=2) + '\n',
        LEAN / 'scripts/Audit.lean': audit,
    }


def main(check):
    names = [t['name'] for t in TARGETS]
    assert len(names) == len(set(names)), 'Duplicate target'
    for path, text in outputs().items():
        if check:
            assert path.read_text() == text, f'Out of sync: {path}'
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
    sources = list((LEAN / 'UMDCBias').glob('*.lean'))
    sources.append(LEAN / 'palomar/UMDCBias/Solution.lean')
    for path in sources:
        clean = strip_comments(path.read_text())
        assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b', clean), path
    challenge = strip_comments((LEAN / 'palomar/UMDCBias/Challenge.lean').read_text())
    assert len(re.findall(r'\bsorry\b', challenge)) == len(TARGETS)
    assert not re.search(r'\b(admit|axiom|native_decide)\b', challenge)
    print(f'{len(TARGETS)} exact theorem interfaces; canonical definitions copied independently.')
    print('No source admissions outside Challenge. Lean, Comparator and NanoDa not executed.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    main(parser.parse_args().check)
