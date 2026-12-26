"""Compare the recurrence to exhaustive trees built by leaf insertion."""
from itertools import combinations
from random import Random
from quartets import Best, QuartetTable, merge, resolutions, reweight


def leaves(tree):
    if isinstance(tree, int):
        return frozenset({tree})
    return leaves(tree[0]) | leaves(tree[1])


def join(u, v):
    return (u, v) if min(leaves(u)) < min(leaves(v)) else (v, u)


def insert(tree, leaf):
    yield join(tree, leaf)
    if isinstance(tree, tuple):
        a, b = tree
        yield from (join(t, b) for t in insert(a, leaf))
        yield from (join(a, t) for t in insert(b, leaf))


def clades(tree):
    yield leaves(tree)
    if isinstance(tree, tuple):
        for child in tree:
            yield from clades(child)


def display(splits, q):
    a, b, c, d = q
    return any(({a, b} <= s and not {c, d} & s)
               or ({c, d} <= s and not {a, b} & s) for s in splits)


def check(n, trees, weights):
    table = QuartetTable(n, weights)
    scores = {}
    all_resolutions = [q for four in combinations(range(n), 4) for q in resolutions(four)]
    prof = {}
    for tree in trees:
        splits = set(clades(tree))
        value = sum(w for q, w in weights.items() if display(splits, q))
        scores[tree] = value
        for q in all_resolutions:
            if display(splits, q):
                prof[q] = merge(prof.get(q), Best(value, 1))
    value = max(scores.values())
    targets = {t for t in trees if scores[t] == value}
    got = list(table.optima())
    assert len(got) == len(targets) and set(got) == targets
    assert table.inside[table.root] == Best(2 * value, len(targets))
    for four in combinations(range(n), 4):
        matched = table.conditional(four)
        assert matched == {q: prof[q] for q in matched}
        changes = dict(zip(matched, (-3, 4, 1)))
        result = reweight(matched, changes)
        reordered_changes = {(d, c, b, a): change for (a, b, c, d), change in changes.items()}
        assert reweight(matched, reordered_changes) == result
        shifted = [v + next(d for q, d in changes.items() if display(set(clades(t)), q))
                   for t, v in scores.items()]
        assert result == Best(max(shifted), shifted.count(max(shifted)))


if __name__ == "__main__":
    rng = Random(20261201)
    trees = [(0, 1)]
    for n in range(4, 8):
        trees = [new for t in trees for new in insert(t, n - 2)]
        assert len(set(trees)) == len(trees)
        all_q = [q for f in combinations(range(n), 4) for q in resolutions(f)]
        witness = set(clades(trees[-1]))
        inputs = [{}, {q: 1 for q in all_q if display(witness, q)},
                  {q: 1 for q in all_q}, {q: rng.randrange(-3, 5) for q in all_q}]
        for weights in inputs:
            check(n, trees, weights)
        print(f"{n} taxa: {len(trees)} exhaustive trees, {len(inputs)} profiles passed")
