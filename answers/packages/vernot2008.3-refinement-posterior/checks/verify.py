"""Independent exact enumeration of trees and whole-tree LCA scores."""

from fractions import Fraction
from itertools import product
from math import comb, prod
from random import Random

from solve import Posterior


def key(tree):
    return (0, tree) if isinstance(tree, str) else (1, tuple(key(c) for c in tree))


def placements(leaf, tree):
    yield tuple(sorted((leaf, tree), key=key))
    if isinstance(tree, tuple):
        for i, child in enumerate(tree):
            for inserted in placements(leaf, child):
                yield tuple(sorted((*tree[:i], inserted, *tree[i + 1:]), key=key))


def enumerate_trees(labels):
    result = {labels[0]}
    for label in labels[1:]:
        result = {new for tree in result for new in placements(label, tree)}
    return result


def species_clades(tree):
    if isinstance(tree, str):
        return frozenset((tree,)), {}
    left, branch1 = species_clades(tree[0])
    right, branch2 = species_clades(tree[1])
    return left | right, {left | right: (left, right), **branch1, **branch2}


def score_node(kids, branches):
    current = kids[0] | kids[1]
    for clade, (left, right) in branches.items():
        if current <= clade and current & left and current & right:
            return (kids[0] <= left and kids[1] <= right) or (kids[1] <= left and kids[0] <= right)
    raise AssertionError("No splitting clade for nonsingleton query")


def ranked_weight(root, branches):
    if root not in branches:
        return 1
    left, right = branches[root]
    return (comb(len(root) - 2, len(left) - 1) * ranked_weight(left, branches)
            * ranked_weight(right, branches))


def lca_score(tree, gene):
    full, branch = species_clades((tree, "exterior"))
    nodes = set(branch) | {frozenset((x,)) for x in full}
    parent = {c: a for a, children in branch.items() for c in children}
    # Birth/termination costs above the coarse polytomy or at its boundary leaves
    # are constant. Only the internal nodes of the given local refinement are scored.
    internal = set(branch) - {full}
    counts = [0, 0]

    def visit(v):
        if not isinstance(v, list):
            return frozenset(("exterior" if v is None else v,))
        a, b = map(visit, v)
        support = a | b
        maps = min((c for c in nodes if support <= c), key=len)
        maps_a, maps_b = (min((c for c in nodes if s <= c), key=len) for s in (a, b))
        duplication = maps_a == maps or maps_b == maps
        if duplication and maps in internal:
            counts[0] += 1
        for next_map in (maps_a, maps_b):
            if next_map == maps:
                continue
            if duplication and maps in internal:
                counts[1] += 1
            while parent[next_map] != maps:
                next_map = parent[next_map]
                if next_map in internal:
                    counts[1] += 1
        return support

    visit(gene)
    return counts


def reference(trees, events, model, genes=(), d_weight=1, l_weight=1):
    z = Fraction(0)
    successes = [Fraction(0)] * len(events)
    for tree in trees:
        root, branches = species_clades(tree)
        weight = 1 if model == "PDA" else ranked_weight(root, branches)
        observed = []
        for event in events:
            left, right = map(frozenset, (event["left"], event["right"]))
            sort = len(left | right) > 1 and score_node((left, right), branches)
            observed.append(sort)
            weight *= Fraction(event.get("like_sort" if sort else "like_dup", 1))
        for gene in genes:
            dups, losses = lca_score(tree, gene)
            weight *= d_weight ** dups * l_weight ** losses
        z += weight
        for i, flag in enumerate(observed):
            if flag:
                successes[i] += weight
    return z, None if z == 0 else [x / z for x in successes]


def random_gene(labels, rng):
    arms = rng.choices(labels, k=rng.randrange(2, 10))
    while len(arms) > 1:
        first = arms.pop(rng.randrange(len(arms)))
        second = arms.pop(rng.randrange(len(arms)))
        arms.append([first, second])
    return arms[0]


def verify():
    checked, probability_checks, samples = 0, 0, 0
    rng = Random(24731)
    for n in range(2, 7):
        names = tuple("ABCDEF"[:n])
        trees = enumerate_trees(names)
        for model in ("PDA", "YHK"):
            prior = Posterior(names, model=model)
            assert prior.normalizer == prior.prior_normalizer()
            events = []
            exact = []
            for a in range(1, n):
                for b in range(1, n - a + 1):
                    events.append({"left": names[:a], "right": names[a:a+b]})
                    nn = a + b
                    if model == "PDA":
                        exact.append(Fraction(
                            prod(range(1, 2*a-2, 2)) * prod(range(1, 2*b-2, 2)),
                            prod(range(1, 2*nn-2, 2))
                        ))
                    else:
                        exact.append(Fraction(2, (nn-1) * comb(nn, a)))
            assert Posterior(names, events, model=model).sorting_marginals() == exact
            probability_checks += len(exact)
            for _ in range(9):
                evidence = [
                    {"left": rng.sample(names, rng.randrange(1, n+1)),
                     "right": rng.sample(names, rng.randrange(1, n+1)),
                     "like_dup": Fraction(rng.randrange(4), 3),
                     "like_sort": Fraction(rng.randrange(4), 3)}
                    for _ in range(5)
                ]
                genes = [random_gene([*names, None], rng) for _ in range(2)]
                x, y = Fraction(1, 2), Fraction(2, 3)
                result = Posterior(names, evidence, genes, model, x, y)
                truth, marginal = reference(trees, evidence, model, genes, x, y)
                assert (result.normalizer, result.sorting_marginals()) == (truth, marginal)
                checked += 1
                if truth:
                    sample = result.sample(rng)
                    root, branches = species_clades(sample)
                    assert root == frozenset(names) and len(branches) == n-1
                    for event in evidence:
                        left, right = map(frozenset, (event["left"], event["right"]))
                        sort = len(left | right) > 1 and score_node((left, right), branches)
                        assert event["like_sort" if sort else "like_dup"] > 0
                    samples += 1
    conflict = [
        {"left": "AB", "right": "C", "like_dup": 0},
        {"left": "AC", "right": "B", "like_dup": 0},
    ]
    for model in ("PDA", "YHK"):
        assert Posterior("ABC", conflict[:1], model=model).normalizer == 1
        assert Posterior("ABC", conflict[1:], model=model).normalizer == 1
        assert Posterior("ABC", conflict, model=model).normalizer == 0
    print(f"{checked} inside/outside and weighted LCA comparisons; "
          f"{probability_checks} marginal formula checks; {samples} posterior draws.")


if __name__ == "__main__":
    verify()
