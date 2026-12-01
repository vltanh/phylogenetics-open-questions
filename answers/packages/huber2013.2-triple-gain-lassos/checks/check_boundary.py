"""Exact boundary fixture: linear nullity one, feasible height fiber a singleton."""
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import json
from gain_lasso import RootedTree, analyze, validate_certificate


def main():
    tree = RootedTree((('a', ('d', 'e')), ('b', 'c')))
    by_clade = {c: v for v, c in tree.clade.items()}
    clusters = [frozenset('abcde'), frozenset('ade'), frozenset('bc'), frozenset('de')]
    vertices = [by_clade[c] for c in clusters]
    h = dict(zip(vertices, map(Q, [2, 1, 0, 0])))
    triples = [('a',)+pair for pair in combinations('bcde', 2)]
    values = [tree.subtree_weight(s, h) for s in triples]
    assert values == list(map(Q, [4, 5, 5, 5, 5, 2]))
    assert tree.admissible_heights(h)
    rows = [tree.triple_row(s) for s in triples]
    result = analyze(tree.internal, rows, values)
    validate_certificate(tree.internal, rows, result)
    assert result['consistent'] and result['nullity'] == 1
    kernel = [result['scale'][v] for v in vertices]
    assert kernel == list(map(Q, [1, -2, -2, 4]))
    for lower, upper, c in rows:
        assert result['scale'][lower] + c*result['scale'][upper] == 0
    # The zero-height cherries impose (-2)*t >= 0 and 4*t >= 0, hence t=0.
    assert h[vertices[2]] == h[vertices[3]] == 0
    assert kernel[2] < 0 < kernel[3]
    for t in [Q(-1, 100), Q(1, 100)]:
        perturbed = {v: h[v]+t*result['scale'][v] for v in tree.internal}
        assert not tree.admissible_heights(perturbed)
        assert [tree.subtree_weight(s, perturbed) for s in triples] == values
    output = {'status': 'passed; exact rational cut-edge computations',
              'tree': '((a,(d,e)),(b,c))', 'anchor': 'a',
              'height_order': ['abcde', 'ade', 'bc', 'de'],
              'heights': [2, 1, 0, 0], 'values': list(map(int, values)),
              'kernel_basis': list(map(int, kernel)), 'linear_nullity': 1,
              'feasibility_constraints': ['-2*t >= 0', '4*t >= 0'],
              'feasible_parameter_set': '{0}', 'lean_invoked': False}
    Path(__file__).with_name('observed-boundary.json').write_text(json.dumps(output, indent=2)+'\n')
    print(json.dumps(output, indent=2))


if __name__ == '__main__':
    main()
