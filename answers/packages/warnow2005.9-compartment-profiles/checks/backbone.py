"""Infer groups and compare constrained searches on the same simulated alignment."""

import heapq
import json
from functools import cache
from itertools import combinations
from pathlib import Path
from random import Random

from experiment import Fitch


@cache
def rooted(labels):
    if len(labels) == 1:
        return labels
    return tuple((left, right)
                 for size in range(1, len(labels))
                 for rest in combinations(labels[1:], size - 1)
                 for left in rooted((labels[0],) + rest)
                 for right in rooted(tuple(x for x in labels[1:] if x not in rest)))


def splits(tree, size):
    """Canonical sides avoid label zero. Suppress the degree-two root."""
    all_bits = (1 << size) - 1
    result = set()

    def visit(node):
        if isinstance(node, int):
            return 1 << node
        a, b = map(visit, node)
        assert not a & b
        union = a | b
        side = all_bits ^ union if union & 1 else union
        if 2 <= side.bit_count() <= size - 2:
            result.add(side)
        return union

    assert visit(tree) == all_bits and len(result) == size - 3
    return frozenset(result)


TREES = tuple((0, t) for t in rooted(tuple(range(1, 8))))
SPLITS = tuple(splits(t, 8) for t in TREES)
assert len(set(SPLITS)) == len(TREES) == 10395


def simulate(n, width, seed, regime):
    rng = Random(seed)
    labels = list(range(n))
    rng.shuffle(labels)
    if regime == "balanced":
        while len(labels) > 1:
            labels = list(zip(labels[::2], labels[1::2], strict=True))
    else:
        while len(labels) > 1:
            x = labels.pop(rng.randrange(len(labels)))
            y = labels.pop(rng.randrange(len(labels)))
            labels.append((x, y))
    truth = labels[0]
    rows = [None] * n

    def descend(node, state):
        if isinstance(node, int):
            rows[node] = state
            return
        for child in node:
            power = 4 if regime == "balanced" else rng.choice((3, 5))
            mask = rng.getrandbits(width)
            for _ in range(power - 1):
                mask &= rng.getrandbits(width)
            descend(child, state ^ mask)

    descend(truth, rng.getrandbits(width))
    return rows, truth


def group(rows):
    """Average linkage on Hamming counts, stopping at eight clusters."""
    n = len(rows)
    active = {i: (1, i, i) for i in range(n)}
    sums = [[0] * i for i in range(2*n)]
    heap = []
    for j in range(n):
        for i in range(j):
            sums[j][i] = d = (rows[i] ^ rows[j]).bit_count()
            heap.append((d, i, j))
    heapq.heapify(heap)
    for k in range(n, 2*n - 8):
        while True:
            _, i, j = heapq.heappop(heap)
            if i in active and j in active:
                break
        ni, ri, left = active.pop(i)
        nj, rj, right = active.pop(j)
        for z, (nz, _, _) in active.items():
            s = sums[max(i, z)][min(i, z)] + sums[max(j, z)][min(j, z)]
            sums[k][z] = s
            heapq.heappush(heap, (s / ((ni + nj) * nz), z, k))
        active[k] = (ni + nj, min(ri, rj), (left, right))
    order = sorted(active.values(), key=lambda record: record[1])
    return [t for _, _, t in order], [r for _, r, _ in order], [m for m, _, _ in order]


def graft(tree, replacements):
    if isinstance(tree, int):
        return replacements[tree]
    return tuple(graft(child, replacements) for child in tree)


def evaluate(tree, tips, join):
    if isinstance(tree, int):
        return tips[tree]
    return join(evaluate(tree[0], tips, join), evaluate(tree[1], tips, join))


def scores(roots, model):
    @cache
    def inside(node):
        if isinstance(node, int):
            return roots[node]
        return model.join(inside(node[0]), inside(node[1]))

    result = [inside(t)[2] for t in TREES]
    inside.cache_clear()
    return result


def infer(rows, width):
    groups, refs, sizes = group(rows)
    model = Fitch(width)
    tips = list(map(model.tip, rows))
    roots = [evaluate(g, tips, model.join) for g in groups]
    exact = scores(roots, model)
    single = scores([(a, b & ~a, v) for a, b, v in roots], model)
    common = set()
    for i in range(8):
        local = [tips[j] for j in refs]
        local[i] = roots[i]
        costs = scores(local, model)
        optimum = min(costs)
        candidates = (t for v, t in zip(costs, SPLITS, strict=True) if v == optimum)
        agree = next(candidates).intersection(*candidates)
        common = common & agree if i else agree
    exact_best = exact.index(min(exact))
    picks = dict(exact=exact_best, single=single.index(min(single)),
                 overlap=min((j for j, s in enumerate(SPLITS) if common <= s),
                             key=exact.__getitem__))
    trees = {key: graft(TREES[j], groups) for key, j in picks.items()}
    losses = {key: exact[j] - exact[exact_best] for key, j in picks.items()}
    for key, tree in trees.items():
        assert evaluate(tree, tips, model.join)[2] == exact[picks[key]]
    return dict(group_sizes=sizes, retained=len(common), optimum=exact[exact_best],
                ties=exact.count(exact[exact_best]), regret=losses), trees, groups


def trial(n, width, seed, regime):
    rows, truth = simulate(n, width, seed, regime)
    record, trees, groups = infer(rows, width)
    reference = splits(truth, n)
    recovered = {k: len(splits(v, n) & reference) for k, v in trees.items()}

    def labels(node):
        if isinstance(node, int):
            return 1 << node
        return labels(node[0]) | labels(node[1])

    # The five internal backbone edges can change under the search.
    clusters = [labels(t) for t in groups]
    fixed = set(splits(graft(TREES[0], groups), n))
    for side in SPLITS[0]:
        bits = sum(x for i, x in enumerate(clusters) if side >> i & 1)
        fixed.remove(bits)
    assert len(fixed) == n - 8
    assert all(fixed <= splits(v, n) for v in trees.values())
    return dict(n=n, width=width, seed=seed, regime=regime, **record,
                correct_fixed=len(fixed & reference), recovered=recovered)


def run():
    return [trial(n, 512, 20050990+i, regime)
            for n in (128, 512, 1024) for regime in ("balanced", "random") for i in range(10)]


def summarize(results):
    for n in sorted({row["n"] for row in results}):
        for regime in ("balanced", "random"):
            rows = [row for row in results if (row["n"], row["regime"]) == (n, regime)]
            fixed = sum(row["correct_fixed"] for row in rows)
            hits = [sum(row["recovered"][k] for row in rows) - fixed
                    for k in ("exact", "single", "overlap")]
            losses = [sum(row["regret"][k] > 0 for row in rows) for k in ("single", "overlap")]
            print(n, regime, fixed, *hits, *losses, sum(row["retained"] for row in rows))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for verification.")
    results = run()
    assert results == json.loads(Path(__file__).with_name("backbone.json").read_text())
    summarize(results)
