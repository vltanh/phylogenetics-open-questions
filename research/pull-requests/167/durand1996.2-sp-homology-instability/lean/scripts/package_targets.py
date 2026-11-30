#!/usr/bin/env python3
"""Generate/check the independent specification and exact Solution signatures.

The Challenge imports Mathlib only and copies the semantic definitions verbatim.
Its intentional `sorry` bodies specify tasks, while every Solution delegates to a
complete source proof in the library. This script does not run Lean or certify a
proof; the comparator and kernel remain subsequent checks.
"""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
MODULES = ['Counting', 'Construction', 'Main']
NAMES = [
    'count_difference_bound', 'alignment_pair_lower_bound', 'sp_lower_bound',
    'optimum_no_gaps', 'optimum_diagonal', 'optimum_homology', 'distinct_input_rows',
    'diagonal_cost', 'shifted_pair_cost', 'shifted_cost', 'shifted_retained_iff',
    'shifted_retained', 'shifted_lost', 'optimum_positive', 'reference_positive',
    'arbitrary_precision_obstruction',
]

def artifacts():
    defs = (ROOT/'HomologyInstability/Defs.lean').read_text()
    shared = defs.split('-- BEGIN SHARED DEFINITIONS\n', 1)[1].split(
        '-- END SHARED DEFINITIONS', 1)[0].rstrip()
    source = '\n'.join((ROOT/f'HomologyInstability/{m}.lean').read_text() for m in MODULES)
    headers = []
    for name in NAMES:
        match = re.search(r'^theorem '+re.escape(name)+r'\b', source, re.M)
        if not match:
            raise AssertionError(name)
        start = match.start()
        end = source.index(' := by', start)
        headers.append(source[start:end])
    start = 'namespace HomologyInstabilityChallenge\n\nopen HomologyInstability\nopen Finset\nopen scoped BigOperators\n\n'
    challenge = 'import Mathlib\n\n-- Independent semantic specification; only these theorem holes are intentional.\n\n'+shared+'\n\n'+start
    challenge += '\n\n'.join(h+' := by\n  sorry' for h in headers)
    challenge += '\n\nend HomologyInstabilityChallenge\n'
    solution = 'import HomologyInstability.Main\n\n'+start
    solution += '\n\n'.join(h+' := by\n  exact HomologyInstability.'+name+' '+_args(h)
                             for name, h in zip(NAMES, headers))
    solution += '\n\nend HomologyInstabilityChallenge\n'
    comparator = {
        'challenge_module': 'HomologyInstability.Challenge',
        'solution_module': 'HomologyInstability.Solution',
        'theorem_names': ['HomologyInstabilityChallenge.'+name for name in NAMES],
        'definition_names': [],
        'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
        'enable_nanoda': True,
    }
    return {'Challenge.lean': challenge, 'Solution.lean': solution,
            'comparator.json': json.dumps(comparator, indent=2)+'\n'}

def _args(header):
    # Explicit arguments are deliberately recorded rather than inferred by a
    # parser that could silently mistake dependent binder types for arguments.
    name = header.split()[1]
    return {
        'count_difference_bound': 'x y hlen hd',
        'alignment_pair_lower_bound': 'A i j hij',
        'sp_lower_bound': 'A',
        'optimum_no_gaps': 'A hopt',
        'optimum_diagonal': 'hk A hopt',
        'optimum_homology': 'hk A hopt i j p r',
        'distinct_input_rows': 'hq i j hij',
        'diagonal_cost': 'hk n q',
        'shifted_pair_cost': 'hk hn hq i j hij',
        'shifted_cost': 'hk hn hq',
        'shifted_retained_iff': 'hk hn i j hij p',
        'shifted_retained': 'hk hn',
        'shifted_lost': 'hk hn',
        'optimum_positive': 'hk hq',
        'reference_positive': 'hk hq',
        'arbitrary_precision_obstruction': 'k r hk hr',
    }[name]

if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--check', action='store_true')
    args = ap.parse_args()
    destination = ROOT/'palomar/HomologyInstability'
    for name, content in artifacts().items():
        path = destination/name
        if args.check:
            assert path.read_text() == content, f'Out of sync: {path}'
        else:
            path.write_text(content)
    print(f'{len(NAMES)} independent signatures and shared definitions match.')
