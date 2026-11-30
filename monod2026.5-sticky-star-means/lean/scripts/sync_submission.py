#!/usr/bin/env python3
"""Generate independent Palomar definitions and exact target signatures; no Lean execution."""
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]
NAMESPACE = 'StickyStarChallenge'
VARIABLES = '\nvariable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]\n\n'
TARGETS = [
    ('Finite', 'oscillation_zero_iff', 'v', 'plain'),
    ('Triangles', 'triangles_le_support', 'v hs', 'plain'),
    ('Triangles', 'oscillation_le_triangles', 'v hs', 'plain'),
    ('Triangles', 'support_coercive', 'v hs', 'plain'),
    ('Gap', 'baseline_distance', "U low high hU' h", 'extremes_in'),
    ('Gap', 'distance_support', "U low high hU' v h", 'extremes_in'),
    ('Gap', 'individual_gap', "U low high w hU' v h hw", 'extremes_in'),
    ('Gap', 'robust_gap', "U low high w hU' hw v hs", 'extremes_in'),
    ('Gap', 'unique_star', "U low high w hU' hw herr v hs hbest", 'extremes_in'),
    ('Gap', 'approximate_mean_error', "U low high w hU' hw herr v hs ε hnear", 'extremes_in'),
    ('Construction', 'comb_height_root', 'r a b', 'plain'),
    ('Construction', 'comb_height_cherry', 'h', 'plain'),
    ('Construction', 'comb_height_interior', 'r a b x hxr hxa hxb', 'plain'),
    ('Construction', 'comb_height_injective', 'r a b x y hxr hxa hxb hyr hya hyb heq', 'plain'),
    ('Construction', 'comb_ultrametric', 'n r a b', 'plain'),
    ('Construction', 'comb_extremes', 'n', 'extremes_out'),
    ('Construction', 'explicit_gap', 'n v hs', 'plain'),
    ('Construction', 'explicit_unique_star', 'n v hs hbest', 'plain'),
]


def target_signature(module, name):
    text = (ROOT/'StickyStar'/f'{module}.lean').read_text()
    start = text.index('theorem '+name+' ')
    end = text.index(' :=', start)
    return text[start:end]


def independent_prefix():
    text = (ROOT/'StickyStar/Defs.lean').read_text()
    text = text.rsplit('end StickyStar', 1)[0]
    text = text.replace('namespace StickyStar', 'namespace '+NAMESPACE)
    construction = (ROOT/'StickyStar/Construction.lean').read_text()
    start = construction.index('def combHeight ')
    end = construction.index('theorem interior_height ')
    return text + '\n' + construction[start:end] + VARIABLES


def main():
    definitions = independent_prefix()
    challenge = definitions
    solution = definitions.replace('import Mathlib', 'import StickyStar.Construction')
    for module, name, args, mode in TARGETS:
        signature = target_signature(module, name)
        challenge += signature + ' := by\n  sorry\n\n'
        solution += signature + ' := by\n'
        if mode == 'extremes_in':
            solution += "  have hU' : StickyStar.Extremes U low high :=\n"
            solution += '    ⟨hU.lower, hU.upper, hU.cherry, hU.root⟩\n'
        if mode == 'extremes_out':
            solution += '  have hU := StickyStar.comb_extremes n\n'
            solution += '  exact ⟨hU.lower, hU.upper, hU.cherry, hU.root⟩\n\n'
        else:
            solution += '  exact StickyStar.' + name + ' ' + args + '\n\n'
    challenge += 'end '+NAMESPACE+'\n'
    solution += 'end '+NAMESPACE+'\n'
    folder = ROOT/'palomar/StickyStar'
    folder.mkdir(parents=True, exist_ok=True)
    (folder/'Challenge.lean').write_text(challenge)
    (folder/'Solution.lean').write_text(solution)
    config = {
        'challenge_module': 'StickyStar.Challenge',
        'solution_module': 'StickyStar.Solution',
        'theorem_names': [NAMESPACE+'.'+name for _, name, _, _ in TARGETS],
        'definition_names': [],
        'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
        'enable_nanoda': True,
    }
    (folder/'comparator.json').write_text(json.dumps(config, indent=2)+'\n')
    audit = 'import StickyStar.Solution\n\n'
    audit += '-- Run only in a subsequent compiled review; no execution is claimed.\n'
    for _, name, _, _ in TARGETS:
        audit += '#print axioms StickyStar.'+name+'\n'
        audit += '#print axioms '+NAMESPACE+'.'+name+'\n'
    (ROOT/'scripts/Audit.lean').write_text(audit)
    print(f'Synchronized {len(TARGETS)} independent Challenge/Solution targets.')


if __name__ == '__main__':
    main()
