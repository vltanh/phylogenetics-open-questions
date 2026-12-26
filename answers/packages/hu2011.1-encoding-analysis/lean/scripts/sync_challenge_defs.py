#!/usr/bin/env python3
"""Generate/check the independent Challenge and matching Solution target signatures."""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
NS = 'AdjacencyRigidity'
TARGETS = [
    ('Matching', 'creation_unique', 'old step new', 'Lemma 1: unique creation'),
    ('Main', 'gain_eq', 'q M hab hold', 'Lemma 1: creation rate'),
    ('Main', 'loss_eq', 'q M hab present uniform', 'Lemma 1: destruction count'),
    ('Matching', 'complete_two', 'M hab hcd hac had hbc hbd', 'Lemma 2: two-edge completion'),
    ('Matching', 'common_creation', 'M hab hcd hac had hbc hbd', 'Lemma 2: common creation'),
    ('Main', 'quantitative_rigidity', 'size q osc first second', 'Theorem 3: quantitative rigidity'),
    ('Main', 'bias_witness', 'size q first second gap', 'Corollary 4: certificate of model mismatch'),
    ('Main', 'zero_gain_oscillation_uniform', 'size q osc', 'Theorem 5: gain condition suffices'),
    ('Main', 'uniform_lumpable', 'q h', 'Theorem 5: converse'),
    ('Main', 'adjacency_lumpable_iff_uniform', 'size q', 'Theorem 5: exact classification'),
    ('Small', 'small_exhaust', 'M', 'Theorem 6: concrete four-extremity state space'),
    ('Small', 'two_gene_classification', 'q', 'Theorem 6: target-rate classification'),
    ('Small', 'two_gene_nonuniform', '', 'Theorem 6: sharp size threshold'),
    ('Sharp', 'quantitative_constant_sharp', '', 'Theorem 7: optimal quantitative constant'),
]


def outputs():
    defs = (ROOT / NS / 'Defs.lean').read_text()
    assert defs.startswith('import Mathlib\n')
    shared = defs.removeprefix('import Mathlib\n').strip()
    ch = 'import Mathlib\n\n-- BEGIN SHARED DEFINITIONS\n' + shared
    ch += '\n-- END SHARED DEFINITIONS\n\nnamespace AdjacencyRigidityChallenge\n'
    ch += 'open AdjacencyRigidity\nvariable {α : Type*} [DecidableEq α] [Fintype α]\n\n'
    sol = 'import AdjacencyRigidity.Sharp\n\nnamespace AdjacencyRigidityChallenge\n'
    sol += 'open AdjacencyRigidity\nvariable {α : Type*} [DecidableEq α] [Fintype α]\n\n'
    for module, name, arguments, label in TARGETS:
        src = (ROOT / NS / (module + '.lean')).read_text()
        match = re.search(r'^theorem ' + re.escape(name) + r'\b[\s\S]*?(?=:= by)', src, re.M)
        assert match, name
        signature = match.group().rstrip()
        ch += f'/-- {label}. -/\n{signature} := by\n  sorry\n\n'
        sol += f'/-- {label}. -/\n{signature} := by\n  exact {NS}.{name}'
        sol += (' ' + arguments) if arguments else ''
        sol += '\n\n'
    ch += 'end AdjacencyRigidityChallenge\n'
    sol += 'end AdjacencyRigidityChallenge\n'
    config = {
        'challenge_module': NS + '.Challenge', 'solution_module': NS + '.Solution',
        'theorem_names': ['AdjacencyRigidityChallenge.' + t[1] for t in TARGETS],
        'definition_names': [], 'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
        'enable_nanoda': True,
    }
    audit = 'import AdjacencyRigidity.Sharp\n\n'
    audit += ''.join('#print axioms ' + NS + '.' + t[1] + '\n' for t in TARGETS)
    return {
        ROOT / 'palomar' / NS / 'Challenge.lean': ch,
        ROOT / 'palomar' / NS / 'Solution.lean': sol,
        ROOT / 'palomar' / NS / 'comparator.json': json.dumps(config, indent=2) + '\n',
        ROOT / 'scripts' / 'Audit.lean': audit,
    }


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--check', action='store_true')
    args = p.parse_args()
    for path, body in outputs().items():
        if args.check:
            assert path.read_text() == body, f'Generated content differs: {path}'
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(body)
    print(f'{len(TARGETS)} target signatures and copied definitions: ' + ('checked' if args.check else 'generated'))
