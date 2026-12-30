"""Exact QR checks with an optional replay of the pinned upstream scoring routine."""
import argparse
import ast
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, permutations, product
from math import isclose
from pathlib import Path
import sys

TAXA = "abcde"
U = frozenset(TAXA)


def key(left, right):
    return frozenset((frozenset(left), frozenset(right)))


TREES = [key(t[:2], t[2:]) for t in
         "abde abce abcd acde acbe acbd adce adbe adbc aecd aebd aebc bcde bdce becd".split()]
MIDDLE = [next(iter(U.difference(*t))) for t in TREES]
CLASSES = {
    "c": [(1,), (2,), (3,), (4, 13), (5, 12), (6, 9), (7, 8, 10, 11, 14, 15)],
    "b": [(1,), (2, 3), (4, 13), (5, 6, 9, 12), (7, 8, 10, 11, 14, 15)],
    "p": [(1,), (2, 3), (4, 13), (8, 11), (5, 6, 7, 9, 10, 12, 14, 15)]}
ARROWS = {"c": [(1, 2), (1, 4), (2, 5), (4, 5), (5, 7), (3, 2), (3, 6), (6, 5)],
          "b": [(1, 2), (1, 4), (2, 5), (4, 5), (5, 7)],
          "p": [(1, 2), (1, 4), (1, 8), (2, 5), (4, 5), (8, 5)]}


def rooted(t):
    if isinstance(t, int):
        return TAXA[t - 1]
    return frozenset(map(rooted, t))


def cherries(t):
    pairs = set()

    def visit(node):
        if isinstance(node, str):
            return {node}
        labels = set().union(*(visit(c) for c in node))
        if len(labels) in (2, 3):
            pairs.add(frozenset(labels if len(labels) == 2 else U - labels))
        return labels
    assert visit(t) == U and len(pairs) == 2
    return frozenset(pairs)


def histories(nodes):
    if len(nodes) == 1:
        yield nodes[0]
    else:
        for i, j in combinations(range(len(nodes)), 2):
            yield from histories([v for h, v in enumerate(nodes) if h not in (i, j)] +
                                 [(nodes[i], nodes[j])])


def clean(labels):
    rest = sorted(U.difference(labels))
    pairs = product(histories(list(labels)), histories(rest)) if rest else histories(list(labels))
    counts = Counter(cherries(t) for t in pairs)
    return [F(counts[t], counts.total()) for t in TREES]


def score(shape, dist, upper):
    groups = {c[0]: [dist[i-1] for i in c] for c in CLASSES[shape]}
    cost = sum(F(abs(x-y), len(c)) for c in groups.values() for x, y in product(c, repeat=2))
    for i, j in ARROWS[shape]:
        weight = F(1, len(groups[i if upper else j]))
        cost += weight * sum(max(0, y-x) for x in groups[i] for y in groups[j])
    return cost


def indexed_roots():
    roots = {}
    for perm in permutations(TAXA):
        a, b, c, d, e = (1+TAXA.index(t) for t in perm)
        names = dict(zip(TAXA, perm))
        indices = [TREES.index(frozenset(frozenset(names[t] for t in pair) for pair in tr))
                   for tr in TREES]
        for shape, tree, split in [('c', ((((a,b),c),d),e), perm[4]),
                                   ('b', (((a,b),c),(d,e)), perm[3:]),
                                   ('p', (((a,b),(d,e)),c), perm[2])]:
            roots[rooted(tree)] = (shape, indices, frozenset(split))
    assert len(roots) == 105
    return roots


def upstream(path, roots, profiles):
    files = {
        'qr/fitness_cost.py': 'd1a793eb60819588c86d663dbb2ba65be027abc0690b4d35261222f103f86f29',
        'qr/adr_theory.py': 'b30ea74a9a58d344c049d340e24b055aba6f96699b37d0b89659a4022fed0ac9',
        'qr/utils.py': '513375594e62ba0eca6f411a6844af0f410fe38d939b04a3ee49ecda97632315',
        'qr/rooted_quintet_indices.npy': '406ae127ffdf916790164fd59fce8162973c3699bdbfbcc79e648cd7e626b74b'}
    for f, digest in files.items():
        assert sha256((path/f).read_bytes()).hexdigest() == digest
    sys.path.insert(0, str(path))
    import numpy as np
    from qr.adr_theory import u2r_mapping
    from qr.fitness_cost import cost
    ix = np.load(path/'qr/rooted_quintet_indices.npy', allow_pickle=False)
    trees = []
    for file in ('caterpillar', 'pseudo_caterpillar', 'balanced'):
        trees.extend(rooted(ast.literal_eval(line.split(']')[1].strip().rstrip(';')))
                     for line in (path/f'qr/topologies/{file}.tre').read_text().splitlines() if line.strip())
    assert len(trees) == len(roots) and set(trees) == set(roots)
    for j, tree in enumerate(trees):
        shape, indices, _ = roots[tree]
        assert j in u2r_mapping[indices[0]]
        for profile in profiles:
            calc = score(shape, [profile[i] for i in indices], True)
            actual = cost(np.array(profile, dtype=float), ix[j], shape, 'd', 100, 1, 0, 1)
            assert isclose(float(calc), actual, abs_tol=1e-12), (j, calc, actual)


def check_disco(path, roots):
    import importlib.util
    import treeswift
    spec = importlib.util.spec_from_file_location('disco', path)
    disco = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(disco)

    def newick(t):
        if isinstance(t, str):
            return t + ':1'
        return '(' + ','.join(map(newick, t)) + '):1'

    def splits(tree, keep):
        labels = {}
        for node in tree.traverse_postorder():
            if node.is_leaf():
                labels[node] = {node.label} & keep
            else:
                labels[node] = set().union(*(labels[c] for c in node.child_nodes()))
        return {key(side, keep-side) for side in labels.values() if 1 < len(side) < len(keep)-1}

    def species(name):
        return name[0]

    for t in roots:
        for top in (t, (t, 'f'), (t, ('a1', 'c1')), (t, (('a1', 'b1'), ('c1', 'd1')))):
            raw = treeswift.read_tree_newick(newick(top).removesuffix(':1') + ';')
            disco.unroot(raw)
            s = raw.newick()
            labels = {n.label for n in raw.traverse_leaves()}
            tree = treeswift.read_tree_newick(s)
            root, _, _ = disco.get_min_root(tree, species)
            disco.reroot_on_edge(tree, root)
            disco.tag(tree, species)
            output = disco.decompose(tree)
            seen = set()
            for subtree in output:
                tips = [n.label for n in subtree.traverse_leaves()]
                assert len(set(map(species, tips))) == len(tips)
                assert seen.isdisjoint(tips)
                seen.update(tips)
                if len(tips) >= 5:
                    disco.unroot(subtree)
                    subtree.suppress_unifurcations()
                    assert splits(raw, set(tips)) == splits(subtree, set(tips))
            assert seen == labels, (s, seen, labels)
            if len(set(map(species, labels))) == len(labels):
                assert len(output) == 1


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--upstream', type=Path)
    parser.add_argument('--disco', type=Path)
    args = parser.parse_args()
    roots = indexed_roots()
    profiles = []
    for label in TAXA:
        vector = clean(label)
        assert vector == [F(2 if t == label else 1, 18) for t in MIDDLE]
        profiles.append(vector)
        for shape, ix, split in roots.values():
            for upper in (True, False):
                cost = score(shape, [vector[i] for i in ix], upper)
                assert (cost == 0) == (split == {label})
    assert clean(TAXA) == [F(1,15)] * 15
    assert clean('de') == [F(int(frozenset('de') in t), 3) for t in TREES]
    for x, y, z in product(range(4), repeat=3):
        vector = [0] * 15
        vector[0], vector[3], vector[12] = x, y, z
        profiles.append(vector)
        for upper in (True, False):
            costs = {''.join(sorted(split)): score(shape, [vector[i] for i in ix], upper)
                     for shape, ix, split in roots.values() if ix[0] == 0}
            B = max(0,y-x) + max(0,z-x)
            assert all(costs[t] == abs(y-z) + B * (1 if upper else F(1,2))
                       for t in ('de','ab','d','e','c'))
            assert costs['a'] + costs['b'] == B + abs(y-z)
            if y != z:
                assert min(costs.values()) < costs['de']
    if args.disco:
        check_disco(args.disco.resolve(), roots)
    if args.upstream:
        profiles.append([i*i % 17 for i in range(15)])
        upstream(args.upstream.resolve(), roots, profiles)
    print('QR clean distributions, root separation and forced-cherry comparisons passed.')


if __name__ == '__main__':
    main()
