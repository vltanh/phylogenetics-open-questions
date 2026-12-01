#!/usr/bin/env python3
"""Reproduce the Palomar statements from the reviewed proof declarations."""
from pathlib import Path
import json
import re

LEAN = Path(__file__).resolve().parents[1]
OUT = LEAN / 'palomar' / 'QuartetErrors'
TARGETS = [
    ('Channel', 'reachable_iff', 'he he1 hp hq', 'Lemma 1'),
    ('Interval', 'interval_feasible_iff', 'he he1 hL hLU hU hq', 'Theorem 2'),
    ('Interval', 'tree_feasible_iff', 'he he1 hq', 'Corollary 3: tree'),
    ('Interval', 'cut_feasible_iff', 'he he1 hq', 'Corollary 3: cut'),
    ('Interval', 'any_tree_feasible_iff', 'he he1 hq', 'Theorem 4: all tree topologies'),
    ('Interval', 'any_cut_feasible_iff', 'he he1 hq', 'Theorem 4: all cut lines'),
    ('Margins', 'tree_margin_sorted', 'hq h01 h12', 'Theorem 4: sorted tree margin'),
    ('Margins', 'cut_margin_sorted', 'h01 h12', 'Theorem 4: sorted cut margin'),
    ('Margins', 'tree_box_lower', 'hq hz h01 h12 hb', 'Theorem 5: tree lower bound'),
    ('Margins', 'tree_box_attainment', 'heta hq h01 h12', 'Theorem 5: tree attainment'),
    ('Margins', 'cut_box_lower', 'hb', 'Theorem 5: cut lower bound'),
    ('Margins', 'cut_box_attainment', 'heta hq h01 h12', 'Theorem 5: cut attainment'),
    ('Margins', 'positive_survives', 'he he1 hp hq hr j hpj', 'Proposition 6: zero-coordinate obstruction'),
    ('Margins', 'positive_tree_attainer', 'hq h01 h12 hmin hspread', 'Proposition 6: positive tree witness'),
    ('FourCycle', 'four_cycle_inverse', 'hq hmin h20 h21', 'Theorem 7'),
    ('FourCycle', 'tree_cycle_ambiguity', 'hq h01 h12 hmin', 'Corollary 8'),
    ('Preservers', 'cut_preserver_iff', 'hM', 'Theorem 9a: all cut preservers'),
    ('Preservers', 'tree_preserver_iff', 'hM', 'Theorem 9b: all tree preservers'),
    ('Preservers', 'cut_preserver_probes_iff', 'hM', 'Theorem 10a: cut probes'),
    ('Preservers', 'tree_preserver_probes_iff', 'hM', 'Theorem 10b: tree probes'),
    ('Preservers', 'tree_preserver_small_error_iff', 'hM he he2 hb', 'Corollary 11a: tree safety'),
    ('Preservers', 'cut_preserver_small_error_iff', 'hM he he2 hb', 'Corollary 11b: cut safety'),
    ('Preservers', 'tree_preserver_cutoff_sharp', '', 'Proposition 12a: tree cutoff'),
    ('Preservers', 'cut_preserver_cutoff_sharp', '', 'Proposition 12b: cut cutoff'),
]


def signature(text, name):
    m = re.search(r'^theorem ' + re.escape(name) + r'\b.*?(?= := by)', text, re.M | re.S)
    if m is None:
        raise ValueError(f'missing signature: {name}')
    return m.group(0)


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    challenge = ['import QuartetErrors.Defs', '', '/-! Statement-only targets. Deliberate placeholders; not the proof development. -/',
                 'namespace QuartetErrorsChallenge', 'open QuartetErrors', '']
    solution = ['import QuartetErrors.Main', '', '/-! Complete proof-script draft. Elaboration and kernel validation are pending. -/',
                'namespace QuartetErrorsChallenge', 'open QuartetErrors', '']
    for module, name, args, label in TARGETS:
        sig = signature((LEAN / 'QuartetErrors' / f'{module}.lean').read_text(), name)
        challenge.extend([f'/-- {label}. -/', sig + ' := by\n  sorry', ''])
        solution.extend([f'/-- {label}; exactly the library statement. -/',
                         sig + f' := by\n  exact QuartetErrors.{name} {args}'.rstrip(), ''])
    for name, lines in [('Challenge', challenge), ('Solution', solution)]:
        lines.extend(['end QuartetErrorsChallenge', ''])
        (OUT / f'{name}.lean').write_text('\n'.join(lines))
    config = {
        'challenge_module': 'QuartetErrors.Challenge',
        'solution_module': 'QuartetErrors.Solution',
        'theorem_names': [f'QuartetErrorsChallenge.{name}' for _, name, _, _ in TARGETS],
        'definition_names': [],
        'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
        'enable_nanoda': True,
    }
    (OUT / 'comparator.json').write_text(json.dumps(config, indent=2) + '\n')
    print(f'Wrote {len(TARGETS)} identical Challenge/Solution targets; no Lean executed.')


if __name__ == '__main__':
    main()
