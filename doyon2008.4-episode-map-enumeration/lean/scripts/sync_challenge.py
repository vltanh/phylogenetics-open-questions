#!/usr/bin/env python3
"""Generate/check theorem signatures and verbatim challenge definitions."""
import argparse
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ('Normalize', 'self_le_lowerHull', 'lower v', 'Lemma 1(a)'),
    ('Normalize', 'upperHull_le_self', 'upper v', 'Lemma 1(a)'),
    ('Normalize', 'lowerHull_monotone', 'lower', 'Lemma 1(b)'),
    ('Normalize', 'upperHull_monotone', 'upper', 'Lemma 1(b)'),
    ('Normalize', 'lowerHull_le_of_monotone', 'lower f hf hl v', 'Lemma 1(c)'),
    ('Normalize', 'le_upperHull_of_monotone', 'upper f hf hu v', 'Lemma 1(c)'),
    ('Normalize', 'feasible_normalize_iff', 'lower upper f', 'Theorem 2'),
    ('Normalize', 'feasible_iff_pairwise', 'lower upper', 'Theorem 3(a)'),
    ('Normalize', 'feasible_iff_hulls', 'lower upper', 'Theorem 3(b)'),
    ('Normalize', 'feasible_pinned_iff', 'lower upper a f p ha', 'Lemma 4'),
    ('Normalize', 'normalized_pinned_budget_iff', 'lower upper a f p score budget ha', 'Theorem 5'),
    ('Search', 'mem_search_iff', 'good oracle hO r p w', 'Theorem 6'),
    ('Search', 'mem_search_root_iff', 'good oracle hO r w', 'Corollary 7'),
    ('Search', 'search_branches_disjoint', 'good oracle hO r p a b hab', 'Theorem 8'),
    ('Examples', 'anchored_surjective', 'f', 'Proposition 9(a)'),
    ('Examples', 'anchored_map_count', 'n', 'Proposition 9(b)'),
    ('Examples', 'anchored_occupied_count', 'f', 'Proposition 9(c)'),
    ('Examples', 'optimal_support_gap', 'x', 'Proposition 10'),
]


def header(module, name):
    text = (ROOT / 'EpisodeMaps' / (module + '.lean')).read_text()
    m = re.search(r'^theorem ' + re.escape(name) + r'\b[\s\S]*?(?= := by)', text, re.M)
    if not m:
        raise ValueError(name)
    return m.group(0)


def generated():
    defs = (ROOT / 'EpisodeMaps/Defs.lean').read_text()
    challenge = defs.replace('namespace EpisodeMaps\n', 'namespace EpisodeMapsChallenge\n').replace('end EpisodeMaps\n', 'end EpisodeMapsChallenge\n')
    challenge += '\nnamespace EpisodeMapsChallenge\n\n'
    solution = 'import EpisodeMaps.Main\n\nnamespace EpisodeMapsChallenge\n\nopen EpisodeMaps\n\n'
    old_group = None
    for module, name, args, source in TARGETS:
        group = 'Bounds' if module == 'Normalize' and name not in ('feasible_pinned_iff', 'normalized_pinned_budget_iff') else ('Pins' if module == 'Normalize' else module)
        if group != old_group:
            if old_group is not None:
                challenge += '\nend ' + old_group + '\n\n'
                solution += '\nend ' + old_group + '\n\n'
            variables = {'Bounds': 'variable {D S : Type*} [Preorder D] [CompleteLattice S]',
                         'Pins': 'variable {D S : Type*} [Preorder D] [DecidableEq D] [CompleteLattice S]',
                         'Search': 'variable {A : Type*} [Fintype A] [DecidableEq A]',
                         'Examples': ''}[group]
            context = 'section ' + group + '\n' + variables + '\n\n'
            challenge += context
            solution += context
            old_group = group
        declaration = '/-- ' + source + '. Source-reviewed draft; uncompiled. -/\n' + header(module, name)
        challenge += declaration + ' := by\n  sorry\n\n'
        solution += declaration + ' := by\n  exact EpisodeMaps.' + name + ' ' + args + '\n\n'
    close = '\nend ' + old_group + '\nend EpisodeMapsChallenge\n'
    challenge += close
    solution += close
    config = {'challenge_module': 'EpisodeMaps.Challenge',
              'solution_module': 'EpisodeMaps.Solution',
              'theorem_names': ['EpisodeMapsChallenge.' + t[1] for t in TARGETS],
              'definition_names': [],
              'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
              'enable_nanoda': True}
    audit = 'import EpisodeMaps.Main\n\n' + '\n'.join('#print axioms EpisodeMaps.' + t[1] for t in TARGETS) + '\n'
    return {'palomar/EpisodeMaps/Challenge.lean': challenge,
            'palomar/EpisodeMaps/Solution.lean': solution,
            'palomar/EpisodeMaps/comparator.json': json.dumps(config, indent=2) + '\n',
            'scripts/Audit.lean': audit}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    for name, content in generated().items():
        path = ROOT / name
        if args.check:
            assert path.read_text() == content, f'Out of sync: {name}'
        else:
            path.write_text(content)
    print(f'{len(TARGETS)} exact target signatures; definitions synchronized; ' + ('checked' if args.check else 'written'))


if __name__ == '__main__':
    main()
