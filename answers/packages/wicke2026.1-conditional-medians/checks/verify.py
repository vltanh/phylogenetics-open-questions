"""Verify synthetic binary networks, conditional medians and rooting updates."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import permutations, product
import json
from pathlib import Path
import random
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from l1n_components import (
    Scaffold, circle_order, complete, fast_hybrids, greedy_splits, objective, plus, score_vec,
)


def orders_of(parts):
    first, *others = parts
    return sorted({circle_order((first, *tail)) for tail in permutations(others)})


def binary_witness(scaffold, circles, hybrid, outgroup):
    root, arcs = scaffold.expanded_arcs(circles, hybrid, outgroup)
    incoming, outgoing = defaultdict(list), defaultdict(list)
    for a, b in arcs:
        incoming[b].append(a)
        outgoing[a].append(b)
    vertices = set(incoming) | set(outgoing)
    assert len(set(arcs)) == len(arcs)
    assert len(outgoing[root]) == 2 and not incoming[root]
    assert all((len(incoming[v]), len(outgoing[v])) in {(1, 2), (2, 1), (1, 0)}
               for v in vertices - {root})
    for v in vertices:
        if len(outgoing[v]) == 0:
            assert v in scaffold.leaves
    remaining = {v: len(incoming[v]) for v in vertices}
    queue = [root]
    for v in queue:
        for u in outgoing[v]:
            remaining[u] -= 1
            if remaining[u] == 0:
                queue.append(u)
    assert len(queue) == len(vertices)
    descendants = {}
    for v in reversed(queue):
        descendants[v] = scaffold.label_mask.get(v, 0)
        for u in outgoing[v]:
            descendants[v] |= descendants[u]
    assert {descendants[v] for v in vertices if len(incoming[v]) == 2} == set(hybrid.values())
    assert all(len([v for v in vertices if isinstance(v, tuple) and v[:2] == ("cycle", b)]) ==
               len(scaffold.adjacent[b]) for b in scaffold.blobs)


def slow_roots(scaffold, weights):
    best = None
    for leaf, name in sorted(scaffold.leaves.items(), key=lambda item: item[1]):
        selected = {}
        score = (0, 0, 0)
        bit = scaffold.label_mask[leaf]
        for b in scaffold.blobs:
            options = [part for part in scaffold.parts(b) if not part & bit]
            selected[b] = min(options, key=lambda p: (-weights.get(p, 0), p))
            score = plus(score, score_vec(weights.get(selected[b], 0), len(scaffold.parts(b))))
        if best is None or score > best[2]:
            best = name, selected, score
    return best


def caterpillar(n, blobs):
    if n == 3:
        return Scaffold([(n, v) for v in range(n)], {v: chr(97+v) for v in range(n)}, blobs)
    edges = [(n, 0), (n, 1), (2*n - 3, n-1), (2*n - 3, n-2)]
    for v in range(n, 2*n - 3):
        edges.append((v, v+1))
    for v in range(n+1, 2*n - 3):
        edges.append((v, v-n+1))
    return Scaffold(edges, {v: chr(97+v) for v in range(n)}, blobs)


def mixed_path(degrees):
    blobs = tuple(range(100, 100 + len(degrees)))
    edges = list(zip(blobs, blobs[1:]))
    leaves = {}
    for i, (blob, degree) in enumerate(zip(blobs, degrees)):
        count = degree - (i > 0) - (i < len(degrees)-1)
        for _ in range(count):
            new = len(leaves)
            leaves[new] = chr(97+new)
            edges.append((blob, new))
    return Scaffold(edges, leaves, blobs)


def one_blob(cherry):
    leaves = {v: chr(97+v) for v in range(6)}
    return Scaffold(
        [(10, 11), *[(11, x) for x in cherry], *[(10, x) for x in leaves if x not in cherry]],
        leaves, (10,),
    )


def weighted_nonmedian(stats):
    a, b = one_blob({1, 2}), one_blob({3, 4})
    circles = orders_of(a.parts(10))
    assert len(circles) == 12 and a.parts(10) != b.parts(10)
    feasible = [h for h in a.parts(10) if not h & 1]
    assert len(feasible) == 4
    alternate_h = (1 << 3) | (1 << 4)
    alternate_circle = {10: orders_of(b.parts(10))[0]}
    alternate = b.features(alternate_circle, {10: alternate_h})
    binary_witness(b, alternate_circle, {10: alternate_h}, "a")
    for weights in [(1, 1, 1, 1), (10000, 1, 1, 1), (100, F(1, 17), F(2, 7), 10)]:
        w_b, w_c, w_h, _ = weights
        t = 1 + (w_b + w_c + w_h) // (11*w_c + 9*w_h)
        profile = []
        for j, order in enumerate(circles):
            selected = {10: feasible[j % 4]}
            binary_witness(a, {10: order}, selected, "a")
            profile.append((a.features({10: order}, selected), t))
        profile.append((alternate, 12*t-1))
        assert 2*sum(w for feature, w in profile if a.parts(10) in feature[0]) > sum(w for _, w in profile)
        _, _, _, chosen = complete(a, profile, outgroup="a")
        improvement = objective(chosen, profile, weights) - objective(alternate, profile, weights)
        assert improvement == 2 * ((11*t-1)*w_c + (9*t-1)*w_h - w_b) > 0
        stats["weighted_global_nonmedian_witnesses"] += 1


def jaccard_nonmedian(stats):
    s = Scaffold(
        [(100, 101), (100, 0), (100, 1), (100, 102), (101, 3), (101, 4),
         (101, 5), (102, 2), (102, 103), (103, 6), (103, 7)],
        {v: chr(97+v) for v in range(8)}, (100, 101),
    )
    shared = (1 << 6) | (1 << 7)
    assert s.splits() == frozenset([min(shared, s.taxa ^ shared)])
    alternatives = {b: orders_of(s.parts(b))[:2] for b in s.blobs}
    hybrid = {100: 1 << 1, 101: 1 << 4}
    choices = []
    for left, right in ((0,0), (0,1), (1,0)):
        circle = {100: alternatives[100][left], 101: alternatives[101][right]}
        binary_witness(s, circle, hybrid, "a")
        choices.append(s.features(circle, hybrid))
    profile = list(zip(choices, (1,3,3)))
    _, _, _, consensus = complete(s, profile, outgroup="a")
    assert consensus == choices[0]
    assert objective(consensus, profile, jaccard=True) == 4
    assert objective(choices[1], profile, jaccard=True) == F(11,3)
    stats["conditional_jaccard_witnesses"] += 1


def reinforcement(stats):
    x, y, z = 0b00101, 0b00011, 0b01100
    f24, f25, f35, f45, f15 = 0b01010, 0b10010, 0b10100, 0b11000, 0b10001
    # Use the canonical (smaller) mask of either side for every split.
    full = 31
    def profile(entries):
        return [(frozenset(min(s, full ^ s) for s in pair), count) for pair, count in entries]
    left = profile([((y,z),3), ((y,f35),2), ((y,f45),1), ((x,f24),2), ((x,f25),2), ((x,f45),1)])
    right = profile([((y,z),3), ((z,f15),2), ((z,f25),1), ((x,f24),2), ((x,f45),2), ((x,f25),1)])
    majority = frozenset([y,z])
    for threshold in (0, F(1,4)):
        assert greedy_splits(left, full, threshold) == greedy_splits(right, full, threshold) == majority
        pooled = greedy_splits(left+right, full, threshold)
        assert x in pooled and not {y,z} & pooled
        stats["reinforcement_witnesses"] += 1


def check_weighted_input():
    scaffold = one_blob({1, 2})
    b, = scaffold.blobs
    order = {b: orders_of(scaffold.parts(b))[0]}
    hybrid = {b: 1 << 3}
    features = scaffold.features(order, hybrid)
    profile = [(features, 2), (features, 1)]
    assert complete(scaffold, iter(profile)) == complete(scaffold, profile)
    try:
        complete(scaffold, [(features, 2), (features, -1)])
    except ValueError:
        return
    raise AssertionError("negative profile weights were accepted")


def randomized(stats):
    rng = random.Random(20261204)
    for n in range(3, 13):
        for _ in range(30):
            blobs = rng.sample(range(n, 2*n-2), rng.randint(0, min(4, n-2)))
            s = caterpillar(n, blobs)
            weights = {part: F(rng.randrange(5), rng.randint(1, 3))
                       for b in s.blobs for part in s.parts(b)}
            assert fast_hybrids(s, weights) == slow_roots(s, weights)
            stats["linear_vs_explicit_roots"] += 1
    for degrees in ((3, 4), (4, 4), (3, 5), (3, 4, 5), (4, 5, 6)):
        s = mixed_path(degrees)
        for _ in range(15):
            weights = {part: F(rng.randrange(5), 3) for b in s.blobs for part in s.parts(b)}
            assert fast_hybrids(s, weights) == slow_roots(s, weights)
            stats["linear_vs_explicit_roots"] += 1

    cases = [
        caterpillar(n, rng.sample(range(n, 2*n-2), rng.randint(1, min(3, n-2))))
        for n in range(4, 9) for _ in range(6)
    ]
    cases += [mixed_path(degrees) for degrees in ((3, 4), (4, 4), (3, 5), (3, 4, 5))
              for _ in range(3)]
    for s in cases:
        orders_by_blob = {b: orders_of(s.parts(b)) for b in s.blobs}
        profile = []
        for _ in range(8):
            leaf = rng.choice(list(s.leaves))
            bit = s.label_mask[leaf]
            order = {b: rng.choice(orders_by_blob[b]) for b in s.blobs}
            hybrid = {b: rng.choice([part for part in s.parts(b) if not part & bit]) for b in s.blobs}
            profile.append((s.features(order, hybrid), F(rng.randint(1, 6), 3)))
        weights = tuple(F(rng.randint(1, 4), rng.randint(1, 4)) for _ in range(4))
        outgroup, circle, hybrid, chosen = complete(s, profile)
        binary_witness(s, circle, hybrid, outgroup)
        best = None
        for pairs in product(*[
            list(product(orders_by_blob[b], s.parts(b))) for b in s.blobs
        ]):
            union = 0
            for _, h in pairs:
                union |= h
            if union == s.taxa:
                continue
            orders = {b: order for b, (order, _) in zip(s.blobs, pairs)}
            selected = {b: h for b, (_, h) in zip(s.blobs, pairs)}
            value = objective(s.features(orders, selected), profile, weights)
            best = value if best is None else min(best, value)
            stats["exhaustively_compared_completions"] += 1
        assert objective(chosen, profile, weights) == best
        stats["conditional_median_profiles"] += 1


if __name__ == "__main__":
    stats = Counter()
    check_weighted_input()
    weighted_nonmedian(stats)
    jaccard_nonmedian(stats)
    reinforcement(stats)
    randomized(stats)
    print(json.dumps(stats, indent=2, sort_keys=True))
