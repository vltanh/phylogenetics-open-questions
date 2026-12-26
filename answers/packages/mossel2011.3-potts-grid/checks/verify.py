"""Exact rational identities and reconstruction on abstract synthetic trees."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import permutations, product
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from potts_grid import (  # noqa: E402
    Clade, SuppressedRoot, agreement, call, reconstruct, retained_distances, root_likelihood,
)


def bits(tree):
    if isinstance(tree, int):
        return (tree,)
    return tuple(sorted(i for child, _ in tree.children for i in bits(child)))


def frontiers(tree):
    level = [tree]
    while isinstance(level[0], Clade):
        level = [child for node in level for child, _ in node.children]
        yield level


def true_frontier_distances(tree, frontier, top):
    addresses = {}

    def visit(node, path):
        addresses[node] = path
        if isinstance(node, Clade):
            for child, length in node.children:
                visit(child, path + ((child, length),))

    visit(tree, ())
    result = {}
    for i, node in enumerate(frontier):
        for j in range(i + 1, len(frontier)):
            other = frontier[j]
            left, right = addresses[node], addresses[other]
            length = sum(a[1] + b[1] for a, b in zip(left, right) if a[0] != b[0])
            if length <= 6 * top:
                result[i, j] = length
    return result


def canonical(tree):
    if isinstance(tree, int):
        return tree
    if isinstance(tree, SuppressedRoot):
        left, right = sorted((tree.left, tree.right), key=bits)
        return SuppressedRoot(canonical(left), canonical(right), tree.length)
    return Clade(tuple((canonical(child), length)
                       for child, length in sorted(tree.children, key=lambda item: bits(item[0]))))


def conditionals(tree, q, step, n):
    return {pattern: root_likelihood(tree, pattern, q, step)
            for pattern in product(range(q), repeat=n)}


def check_permutation_degradation():
    q, step, top = 3, F(4, 5), 3
    tree = Clade(((Clade(((0, 1), (1, 2))), 1), (Clade(((2, 3), (3, 1))), 2)))
    homogeneous = Clade(((Clade(((0, top), (1, top))), top),
                          (Clade(((2, top), (3, top))), top)))
    before = conditionals(tree, q, step, 4)
    target = conditionals(homogeneous, q, step, 4)
    alphabet_permutations = tuple(permutations(range(q)))
    # Descendant permutations act before the permutations of ancestral blocks.
    blocks = [((0,), 1), ((1,), 2), ((2,), 3), ((3,), 1), ((0, 1), 1), ((2, 3), 2)]
    for root in range(q):
        law = {y: p[root] for y, p in before.items()}
        for block, units in blocks:
            keep = step**(top - units)
            out = defaultdict(F)
            for pattern, mass in law.items():
                out[pattern] += keep * mass
                for sigma in alphabet_permutations:
                    y = tuple(sigma[x] if i in block else x for i, x in enumerate(pattern))
                    out[y] += (1 - keep) * mass / len(alphabet_permutations)
            law = dict(out)
        assert law == {y: p[root] for y, p in target.items()}
    print("PASS: exact conditional degradation on heterogeneous three-state quartet")


def check_calibration():
    q, step = 3, F(4, 5)
    a = Clade(((0, 1), (2, 1)))
    b = Clade(((1, 2), (3, 3)))
    tree = Clade(((a, 2), (b, 1)))
    laws = conditionals(tree, q, step, 4)
    a_rate = b_rate = raw = F()
    for y, given_root in laws.items():
        weight = sum(given_root) / q
        h_a, best_a = call(a, y, q, step)
        h_b, best_b = call(b, y, q, step)
        a_rate += weight * best_a
        b_rate += weight * best_b
        raw += weight * agreement(h_a, h_b)
    convert = lambda x: (q * x - 1) / (q - 1)
    assert convert(raw) == convert(a_rate) * convert(b_rate) * step**3
    print("PASS: exact observable maximum-posterior calibration with ties")


def make_tree(labels, branching, top, rng):
    if len(labels) == 1:
        return labels[0]
    share = len(labels) // branching
    return Clade(tuple(
        (make_tree(labels[i:i+share], branching, top, rng), rng.randint(1, top))
        for i in range(0, len(labels), share)
    ))


def expected_tree(tree, branching):
    if branching == 2:
        (left, a), (right, b) = tree.children
        return canonical(SuppressedRoot(left, right, a + b))
    return canonical(tree)


def simulation(tree, q, step, n, sites, rng):
    def descend(node, state, pattern):
        if isinstance(node, int):
            pattern[node] = state
        else:
            for child, length in node.children:
                fidelity = step**length
                child_state = state if rng.randrange(fidelity.denominator) < fidelity.numerator else rng.randrange(q)
                descend(child, child_state, pattern)

    output = Counter()
    for _ in range(sites):
        y = [0] * n
        descend(tree, rng.randrange(q), y)
        output[tuple(y)] += 1
    return output


def check_reconstruction():
    rng = random.Random(281)
    cases = [(2, 2, 2, 2), (2, 2, 3, 3), (2, 3, 2, 3), (3, 2, 2, 3)]
    for q, b, height, top in cases:
        n = b**height
        labels = list(range(n))
        rng.shuffle(labels)
        tree = make_tree(labels, b, top, rng)
        step = F(4, 5)
        exact = {y: sum(given_root) / q for y, given_root in conditionals(tree, q, step, n).items()}
        assert sum(exact.values()) == 1
        got = canonical(reconstruct(exact, q, b, step, top))
        assert got == expected_tree(tree, b)
        for level in frontiers(tree):
            d = retained_distances(level, exact, q, step, top)
            assert d == true_frontier_distances(tree, level, top)
    print("PASS: exact population recovery on four binary and ternary examples")
    for q, b, height, top in [(2, 3, 2, 2), (3, 2, 3, 2)]:
        n = b**height
        labels = list(range(n))
        rng.shuffle(labels)
        tree = make_tree(labels, b, top, rng)
        step = F(9, 10)
        counts = simulation(tree, q, step, n, 14_000, rng)
        assert canonical(reconstruct(counts, q, b, step, top)) == expected_tree(tree, b)
    print("PASS: observed-site reconstruction on two seeded synthetic samples")


if __name__ == "__main__":
    check_permutation_degradation()
    check_calibration()
    check_reconstruction()
