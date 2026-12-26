"""Generate the complete ADR signature table and explicit contradiction witnesses.

Canonical classes and Hasse edges are credited to ADR (2011), as displayed in
QR-STAR (2023), Figure 1. Rooted trees are enumerated independently by all label
permutations of the three shapes, then deduplicated by unordered child pairs.
"""

import argparse
import json
from itertools import permutations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CLASSES = {
    'c': [[0], [1], [2], [3, 12], [4, 11], [5, 8], [6, 7, 9, 10, 13, 14]],
    'b': [[0], [1, 2], [3, 12], [4, 5, 8, 11], [6, 7, 9, 10, 13, 14]],
    'p': [[0], [1, 2], [3, 12], [7, 10], [4, 5, 6, 8, 9, 11, 13, 14]],
}
ARROWS = {
    'c': [(0, 1), (0, 3), (1, 4), (3, 4), (4, 6), (2, 1), (2, 5), (5, 4)],
    'b': [(0, 1), (0, 2), (1, 3), (2, 3), (3, 4)],
    'p': [(0, 1), (0, 2), (0, 3), (1, 4), (2, 4), (3, 4)],
}
SHAPES = {
    'c': ((((0, 1), 2), 3), 4),
    'b': (((0, 1), 2), (3, 4)),
    'p': (((0, 1), (3, 4)), 2),
}
CHERRIES = [
    ((0, 1), (3, 4)), ((0, 1), (2, 4)), ((0, 1), (2, 3)),
    ((0, 2), (3, 4)), ((0, 2), (1, 4)), ((0, 2), (1, 3)),
    ((0, 3), (2, 4)), ((0, 3), (1, 4)), ((0, 3), (1, 2)),
    ((0, 4), (2, 3)), ((0, 4), (1, 3)), ((0, 4), (1, 2)),
    ((1, 2), (3, 4)), ((1, 3), (2, 4)), ((1, 4), (2, 3)),
]
INDEX = {frozenset(map(frozenset, pair)): i for i, pair in enumerate(CHERRIES)}


def canonical(tree):
    if isinstance(tree, int):
        return tree
    return tuple(sorted((canonical(tree[0]), canonical(tree[1])), key=repr))


def relabel(tree, permutation):
    if isinstance(tree, int):
        return permutation[tree]
    return canonical(tuple(relabel(child, permutation) for child in tree))


def relations(record):
    groups = record['classes']
    eq = {(i, j) for i in range(15) for j in range(15) if groups[i] == groups[j]}
    gt = {(i, j) for i in range(15) for j in range(15)
          if (groups[i], groups[j]) in ARROWS[record['shape']]}
    return eq, gt


def make_table():
    by_tree = {}
    for shape, tree in SHAPES.items():
        for permutation in permutations(range(5)):
            rooted = relabel(tree, permutation)
            mapping = [INDEX[frozenset(frozenset(permutation[x] for x in c) for c in pair)]
                       for pair in CHERRIES]
            groups = [None] * 15
            for c, members in enumerate(CLASSES[shape]):
                for i in members:
                    groups[mapping[i]] = c
            record = {'shape': shape, 'classes': groups, 'tree': rooted}
            if rooted in by_tree:
                assert relations(by_tree[rooted]) == relations(record), \
                    'Signature must respect shape automorphisms.'
            else:
                by_tree[rooted] = record
    table = [by_tree[tree] for tree in sorted(by_tree, key=repr)]
    assert len(table) == 105
    assert [sum(row['shape'] == s for row in table) for s in ('c', 'b', 'p')] == [60, 30, 15]
    return table


def make_witnesses(table):
    witness = []
    for r, true in enumerate(table):
        te, tg = relations(true)
        row = []
        for s, false in enumerate(table):
            fe, fg = relations(false)
            candidates = ([(0, i, j) for i, j in sorted(fe & tg)] +
                          [(1, i, j) for i, j in sorted(fg & te)] +
                          [(2, i, j) for i, j in sorted(fg) if (j, i) in tg])
            if r == s:
                row.append((0, 0, 0))
            else:
                assert candidates, (r, s)
                row.append(candidates[0])
        witness.append(row)
    return witness


def vec(values):
    return '#v[' + ', '.join(map(str, values)) + ']'


def rows(values):
    return '#v[\n    ' + ',\n    '.join(map(vec, values)) + ']'


def outputs():
    table = make_table()
    witness = make_witnesses(table)
    shape_ids = {'c': 0, 'b': 1, 'p': 2}
    data = 'import Mathlib\n\nnamespace MarginRooting\n\n-- BEGIN SHARED DEFINITIONS\n\n'
    data += 'abbrev Root := Fin 105\nabbrev Outcome := Fin 15\n\n'
    data += 'def rootShape (r : Root) : Fin 3 :=\n  ('
    data += vec(shape_ids[r['shape']] for r in table) + ' : Vector (Fin 3) 105).get r\n\n'
    data += 'def rootClass (r : Root) (i : Outcome) : Fin 7 :=\n  (('
    data += rows(r['classes'] for r in table) + ' : Vector (Vector (Fin 7) 15) 105).get r).get i\n\n'
    data += 'def classArrow (shape : Fin 3) (i j : Fin 7) : Bool :=\n'
    data += '  match shape.val with\n'
    for sid, shape in enumerate(('c', 'b', 'p')):
        tag = str(sid) if sid < 2 else '_'
        data += '  | ' + tag + ' => decide (' + ' ∨ '.join(
            f'(i = {a} ∧ j = {b})' for a, b in ARROWS[shape]) + ')\n'
    data += '\n-- END SHARED DEFINITIONS\n\nend MarginRooting\n'
    cert = ('import MarginRooting.Defs\n\nset_option maxRecDepth 4096\n'
            'set_option maxHeartbeats 4000000\n\nnamespace MarginRooting\n\n')
    cert += 'private abbrev WitnessRow := Vector (Fin 3 × Outcome × Outcome) 105\n\n'
    row_names = [f'witnessRow{index}' for index in range(len(witness))]
    for name, row in zip(row_names, witness, strict=True):
        cert += f'private def {name} : WitnessRow :=\n  '
        cert += vec(f'({k}, {i}, {j})' for k, i, j in row) + '\n\n'
    cert += '/-- Explicit witnesses; diagonal entries are unused. Generated by checks/build_tables.py. -/\n'
    cert += 'def witnessTable (r s : Root) : Fin 3 × Outcome × Outcome :=\n  (('
    cert += vec(row_names) + ' : Vector WitnessRow 105).get r).get s\n\n'
    cert += '''def WitnessAt (r s : Root) (w : Fin 3 × Outcome × Outcome) : Prop :=
  match w.1.val with
  | 0 => EqualPair s w.2.1 w.2.2 ∧ GreaterPair r w.2.1 w.2.2
  | 1 => GreaterPair s w.2.1 w.2.2 ∧ EqualPair r w.2.1 w.2.2
  | _ => GreaterPair s w.2.1 w.2.2 ∧ GreaterPair r w.2.2 w.2.1

/-- The finite certificate is checked row by row in the kernel. -/
instance (r s : Root) (w : Fin 3 × Outcome × Outcome) : Decidable (WitnessAt r s w) := by
  unfold WitnessAt
  split <;> infer_instance

theorem certificate_valid : ∀ r s : Root, r = s ∨ WitnessAt r s (witnessTable r s) := by
  intro r
  fin_cases r <;> decide +kernel

theorem witnessAt_implies {r s : Root} (w : Fin 3 × Outcome × Outcome)
    (h : WitnessAt r s w) : Contradiction r s := by
  rcases w with ⟨k, i, j⟩
  refine ⟨i, j, ?_⟩
  fin_cases k
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- All 10,920 ordered pairs of distinct rooted-quintet signatures are separated. -/
theorem all_signatures_separated (r s : Root) (hne : r ≠ s) : Contradiction r s :=
  witnessAt_implies _ ((certificate_valid r s).resolve_left hne)

end MarginRooting
'''
    return {
        ROOT/'checks/tables.json': json.dumps({'topology_cherries': CHERRIES, 'arrows': ARROWS,
                                               'rooted_signatures': table,
                                               'witnesses': witness}, indent=2) + '\n',
        ROOT/'lean/MarginRooting/TableData.lean': data,
        ROOT/'lean/MarginRooting/Tables.lean': cert,
    }


def main(check):
    for path, contents in outputs().items():
        if check:
            assert path.read_text() == contents, f'Out-of-date table: {path}'
        else:
            path.write_text(contents)
    print('105 labeled rooted signatures; 10,920 explicit direct-inequality contradiction witnesses.')
    print('Python exact table check only; Lean compilation was not run.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    main(parser.parse_args().check)
