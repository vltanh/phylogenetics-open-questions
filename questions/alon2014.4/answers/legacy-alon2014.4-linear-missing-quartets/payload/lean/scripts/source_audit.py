#!/usr/bin/env python3
"""Source-only alignment audit. Does not invoke Lean or claim elaboration."""
from pathlib import Path
import json
import re

PROJECT = Path(__file__).resolve().parents[1]
PALOMAR = PROJECT / 'palomar/LinearQuartets'


def strip_comments(text):
    out, i, depth = [], 0, 0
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
            i = len(text) if end < 0 else end
        else:
            out.append(text[i])
            i += 1
    assert depth == 0, 'unclosed block comment'
    return ''.join(out)


def header(text, name):
    start = text.index('theorem ' + name + ' ')
    end = text.index(' :=', start)
    return text[start:end]


def main():
    targets = json.loads((PROJECT / 'scripts/targets.json').read_text())
    challenge = (PALOMAR / 'Challenge.lean').read_text()
    solution = (PALOMAR / 'Solution.lean').read_text()
    definitions = (PROJECT / 'LinearQuartets/Defs.lean').read_text()
    shared = definitions[definitions.index('namespace LinearQuartets'):].strip()
    copied = challenge.split('-- BEGIN SHARED DEFINITIONS\n')[1].split('\n-- END SHARED DEFINITIONS')[0].strip()
    assert copied == shared, 'Challenge definitions drifted'
    assert re.findall(r'^public import (.+)$', challenge, re.M) == ['Mathlib']
    assert 'LinearQuartets.Challenge' not in solution
    assert len(challenge.splitlines()) <= 1000
    assert len(challenge.encode()) <= 100 * 1024
    config = json.loads((PALOMAR / 'comparator.json').read_text())
    assert config['theorem_names'] == ['LinearQuartetsChallenge.' + t['name'] for t in targets]
    for target in targets:
        lib = (PROJECT / 'LinearQuartets' / (target['module'] + '.lean')).read_text()
        assert header(lib, target['name']) == target['header']
        assert header(challenge, target['name']) == target['header']
        assert header(solution, target['name']) == target['header']
        assert 'exact LinearQuartets.' + target['name'] in solution
    files = list(PROJECT.rglob('*.lean'))
    holes = 0
    for path in files:
        assert path.read_text().splitlines()[0] == 'module', str(path)
        code = strip_comments(path.read_text())
        assert not re.search(r'\b(axiom|admit|native_decide|unsafe)\b', code), str(path)
        count = len(re.findall(r'\bsorry\b', code))
        if path.name == 'Challenge.lean':
            holes = count
        else:
            assert count == 0, str(path)
        if path.parent.name == 'LinearQuartets' and path.name != 'Audit.lean':
            assert '@[expose] public section' in code, str(path)
    assert holes == len(targets)
    receipt = {'lean_files': len(files), 'targets': len(targets),
               'challenge_lines': len(challenge.splitlines()),
               'challenge_bytes': len(challenge.encode()), 'challenge_holes': holes,
               'proof_development_holes': 0, 'shared_definitions_identical': True,
               'theorem_headers_identical': True,
               'status': 'source checks passed; no Lean elaboration or kernel execution'}
    (PROJECT / 'scripts/source_audit.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps(receipt, indent=2))


if __name__ == '__main__':
    main()
