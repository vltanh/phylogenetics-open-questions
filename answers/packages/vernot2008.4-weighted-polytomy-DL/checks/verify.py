"""Compare the subset score to full expansion and direct LCA reconciliation."""

from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from weighted_dl import distribution, expected_counts, kingman, uniform_topologies


def direct_cost(gene, species):
    paths = {}

    def traverse(node, path):
        if isinstance(node, tuple):
            for i, child in enumerate(node):
                traverse(child, path + (i,))
        else:
            paths[node] = path

    traverse(species, ())

    def lca(a, b):
        common = []
        for x, y in zip(a, b):
            if x != y:
                break
            common.append(x)
        return tuple(common)

    def count(node):
        if not isinstance(node, tuple):
            return paths[node], 0, 0
        a, da, la = count(node[0])
        b, db, lb = count(node[1])
        g = lca(a, b)
        duplication = (a == g or b == g)
        return g, da + db + int(duplication), la + lb + len(a) + len(b) - 2 * len(g) - 2 * int(not duplication)

    _, duplications, losses = count(gene)
    return duplications, losses


@cache
def root_shapes(lineages):
    """Topology templates and declared split choices, independent of scoring."""
    if len(lineages) == 1:
        return ((lineages[0], ()),)
    first, *remaining = lineages
    result = []
    for size in range(len(remaining)):
        for subset in combinations(remaining, size):
            left = (first,) + subset
            right = tuple(i for i in remaining if i not in subset)
            choice = sum(1 << i for i in lineages), sum(1 << i for i in left), sum(1 << i for i in right)
            for (a, aa), (b, bb) in product(root_shapes(left), root_shapes(right)):
                result.append(((a, b), (choice,) + aa + bb))
    return tuple(result)


def expand(species, prior, path=()):
    if not isinstance(species, tuple):
        return [(species, Q(1))]
    subtrees = [expand(child, prior, path + (i,)) for i, child in enumerate(species)]

    def replace(node, replacements):
        if isinstance(node, tuple):
            return tuple(replace(c, replacements) for c in node)
        return replacements[node]

    result = []
    for grouped in product(*subtrees):
        children, probs = zip(*grouped, strict=True)
        for binary, choices in root_shapes(tuple(range(len(children)))):
            mass = Q(1)
            for p in probs:
                mass *= p
            for choice in choices:
                mass *= prior(path, *choice)
            if mass:
                result.append((replace(binary, children), mass))
    return result


def biased(path, full, left, right):
    # Exercise unequal, label-sensitive probabilities and zero-mass splits.
    options = [a for a in range(1, full) if (a & full) == a and a & -full]
    weights = {a: (a + len(path)) % 5 for a in options}
    total = sum(weights.values())
    return Q(weights[left], total) if total else Q(1, len(options))


def random_gene(species, rng, count):
    pending = rng.choices(species, k=count)
    while len(pending) > 1:
        a = pending.pop(rng.randrange(len(pending)))
        b = pending.pop(rng.randrange(len(pending)))
        pending.append((a, b))
    return pending[0]


def check_distribution():
    rng = Random(1003)
    tested = 0
    for species, labels in [
        (("A", "B", "C", "D"), "ABCD"),
        ((("A", "B", "C"), ("D", "E", "F"), "G"), "ABCDEFG"),
        (("A", ("B", "C", "D", "E"), "F"), "ABCDEF"),
        (("A", "B", "C", "D", "E"), "ABCDE"),
        (("A", ("B", "C")), "ABC"),
    ]:
        for prior in (kingman, uniform_topologies, biased):
            support = expand(species, prior)
            assert sum(mass for _, mass in support) == 1
            for _ in range(27):
                gene = random_gene(labels, rng, rng.randrange(1, 10))
                truth = defaultdict(Q)
                for resolved, mass in support:
                    truth[direct_cost(gene, resolved)] += mass
                result = distribution(gene, species, prior)
                assert result == truth
                assert all(d >= 0 and l >= 0 for d, l in result)
                assert expected_counts(result) == tuple(
                    sum(direct_cost(gene, resolved)[axis] * p for resolved, p in support)
                    for axis in (0, 1)
                )
                tested += 1
    print(f"{tested} exact bivariate cost laws matched exhaustive binary resolutions")


def canonical_node(a, b):
    return tuple(sorted((a, b), key=repr))


def all_merge_histories(partition):
    if len(partition) == 1:
        yield partition[0]
        return
    for a, b in combinations(range(len(partition)), 2):
        fused = canonical_node(partition[a], partition[b])
        yield from all_merge_histories(tuple(node for i, node in enumerate(partition)
                                           if i not in (a, b)) + (fused,))


def canon(node):
    if isinstance(node, tuple):
        return canonical_node(*(canon(c) for c in node))
    return node


def check_kingman():
    from collections import Counter
    for n in range(2, 7):
        labels = tuple(range(n))
        seen = Counter(all_merge_histories(labels))
        direct = {t: Q(w, seen.total()) for t, w in seen.items()}
        predicted = {canon(t): w for t, w in expand(labels, kingman)}
        assert direct == predicted
    assert direct_cost(((0, 1), (2, 3)), ((0, 1), (2, 3))) == (0, 0)
    for t, probability in expand((0, 1, 2, 3), kingman):
        assert probability == (Q(1, 9) if all(isinstance(a, tuple) for a in t) else Q(1, 18))
    balanced = ((0, 1), (2, 3))
    caterpillar = (((0, 1), 2), 3)
    assert distribution(balanced, (0, 1, 2, 3), kingman)[0, 0] == Q(1, 9)
    assert distribution(caterpillar, (0, 1, 2, 3), kingman)[0, 0] == Q(1, 18)
    assert distribution(balanced, (0, 1, 2, 3), uniform_topologies)[0, 0] == Q(1, 15)
    print("Kingman resolution law matched all merger histories through six lineages")
    print("Four-lineage balanced and caterpillar probabilities were 1/9 and 1/18")


def verify_fixed_binary_nodes():
    def polytomy_only(path, full, left, right):
        assert path == ()
        return kingman(path, full, left, right)

    species = (("a", "b"), "c", "d")
    gene = (("a", "b"), ("c", "d"))
    assert distribution(gene, species, polytomy_only) == distribution(gene, species)


if __name__ == "__main__":
    verify_fixed_binary_nodes()
    check_distribution()
    check_kingman()
