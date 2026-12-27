"""Exact finite route and mask checks. Run with Python 3, without dependencies."""

from collections import deque
from fractions import Fraction
from itertools import combinations
from math import prod
from random import Random


def grid(m, n, seed):
    rng = Random(seed)
    source = (0, 0, "S")
    sink = (m + 1, n + 1, "T")
    vertices = [
        (i, j, state)
        for i in range(m + 1)
        for j in range(n + 1)
        for state in "MDI"
    ]
    vertices = sorted([source, *vertices, sink], key=lambda v: (sum(v[:2]), v))
    edges = {}
    for u in vertices:
        i, j, _ = u
        outgoing = []
        for di, dj, state in [(1, 1, "M"), (1, 0, "D"), (0, 1, "I")]:
            if i + di <= m and j + dj <= n:
                outgoing.append(((i + di, j + dj, state), rng.randrange(5)))
        if i == m and j == n:
            outgoing.append((sink, rng.randrange(1, 5)))
        edges[u] = outgoing
    return source, sink, vertices, edges


def enumerate_routes(edges, current, sink):
    if current == sink:
        yield (current,), 1
    for nxt, weight in edges[current]:
        if weight:
            for suffix, total in enumerate_routes(edges, nxt, sink):
                yield (current, *suffix), weight * total


def forward(vertices, edges, begin, end):
    lo_i, lo_j, _ = begin
    hi_i, hi_j, _ = end
    mass = {begin: 1}
    for u in vertices:
        if u not in mass:
            continue
        for v, weight in edges[u]:
            i, j, _ = v
            if lo_i <= i <= hi_i and lo_j <= j <= hi_j:
                mass[v] = mass.get(v, 0) + mass[u] * weight
    return mass.get(end, 0)


def backward(vertices, edges, sink):
    mass = {sink: 1}
    for u in reversed(vertices):
        if u != sink:
            mass[u] = sum(weight * mass[v] for v, weight in edges[u])
    return mass


def intervals(anchors, vertices, edges, source, sink):
    z = forward(vertices, edges, source, sink)
    left = [forward(vertices, edges, source, v) for v in anchors]
    right = backward(vertices, edges, sink)
    bridge = [
        forward(vertices, edges, a, b) for a, b in zip(anchors, anchors[1:])
    ]
    products = [1]
    zeros = [0]
    for d in bridge:
        products.append(products[-1] * (d or 1))
        zeros.append(zeros[-1] + (d == 0))

    def query(a, b):
        if zeros[b] != zeros[a]:
            return Fraction(0)
        return Fraction(left[a] * right[anchors[b]] * products[b], z * products[a])

    return query


def best_mask(r, weights, length, budget, threshold, p):
    lower = []
    left = 0
    for b in range(r):
        while left <= b and p(left, b) < threshold:
            left += 1
        lower.append(left)

    prefix = [0]
    for weight in weights:
        prefix.append(prefix[-1] + weight)
    score = [[0] * (r + 1)]
    beginning = [[None] * (r + 1)]
    for t in range(1, budget + 1):
        row, starts, candidates = [0], [None], deque()
        for b in range(r):
            while candidates and candidates[0][0] < lower[b]:
                candidates.popleft()
            a = b - length + 1
            if a >= lower[b]:
                candidate = score[t - 1][max(0, a - 1)] - prefix[a]
                while candidates and candidates[-1][1] <= candidate:
                    candidates.pop()
                candidates.append((a, candidate))
            if candidates and prefix[b + 1] + candidates[0][1] > row[-1]:
                a, score_at_start = candidates[0]
                row.append(prefix[b + 1] + score_at_start)
                starts.append(a)
            else:
                row.append(row[-1])
                starts.append(None)
        score.append(row)
        beginning.append(starts)

    b, t, blocks = r, budget, []
    while b and t:
        a = beginning[t][b]
        if a is None:
            b -= 1
        else:
            blocks.append((a, b - 1))
            b = max(0, a - 1)
            t -= 1
    return score[budget][r], blocks[::-1]


def runs(indices):
    out = []
    for a in indices:
        if out and a == out[-1][1] + 1:
            out[-1] = out[-1][0], a
        else:
            out.append((a, a))
    return out


def brute_masks(weights, length, budget, threshold, p):
    return max(
        sum(weights[i] for i in indices)
        for k in range(len(weights) + 1)
        for indices in combinations(range(len(weights)), k)
        if len(runs(indices)) <= budget
        and all(b - a + 1 >= length and p(a, b) >= threshold for a, b in runs(indices))
    )


def check_mask(weights, length, budget, threshold, p):
    total, blocks = best_mask(len(weights), weights, length, budget, threshold, p)
    selected = [i for a, b in blocks for i in range(a, b + 1)]
    assert runs(selected) == blocks
    assert len(blocks) <= budget
    assert all(b - a + 1 >= length and p(a, b) >= threshold for a, b in blocks)
    assert sum(weights[i] for i in selected) == total
    assert total == brute_masks(weights, length, budget, threshold, p)
    return selected


def main():
    graph_count = mask_count = deque_count = 0
    for m in range(2, 5):
        for n in range(2, 5):
            for seed in range(16):
                source, sink, vertices, edges = grid(m, n, seed)
                routes = [(set(route), w) for route, w in enumerate_routes(edges, source, sink)]
                z = sum(w for _, w in routes)
                if not z:
                    continue
                graph_count += 1
                display = max((path for path, _ in routes), key=lambda p: sum(v[2] == "M" for v in p))
                anchors = sorted(v for v in display if v[2] == "M")
                p = intervals(anchors, vertices, edges, source, sink)

                def support(selected):
                    return Fraction(sum(w for path, w in routes if selected <= path), z)

                for a in range(len(anchors)):
                    for b in range(a, len(anchors)):
                        assert p(a, b) == support(set(anchors[a : b + 1]))
                for length in range(1, 4):
                    for budget in range(1, 4):
                        for epsilon in (Fraction(0), Fraction(1, 5), Fraction(9, 10)):
                            weights = [(i + 2 * seed) % 7 for i in range(len(anchors))]
                            selected = check_mask(weights, length, budget, 1 - epsilon / budget, p)
                            chosen = [anchors[i] for i in selected]
                            assert support(set(chosen)) >= 1 - epsilon
                            if chosen:
                                chosen_p = intervals(chosen, vertices, edges, source, sink)
                                assert chosen_p(0, len(chosen) - 1) == support(set(chosen))
                            mask_count += 1

    # Independent Bernoulli anchor failures give larger exact test instances.
    for seed in range(16):
        rng = Random(seed)
        weights = [rng.randrange(10) for _ in range(9)]
        probabilities = [Fraction(rng.randrange(1, 11), 10) for _ in weights]

        def p(a, b):
            return prod(probabilities[a : b + 1])

        for length in range(1, 4):
            for budget in range(1, 4):
                for threshold in (Fraction(1, 10), Fraction(1, 3), Fraction(2, 3), Fraction(1)):
                    check_mask(weights, length, budget, threshold, p)
                    deque_count += 1

    # A pair of anchors can have positive marginals but zero bridge mass.
    s, a, b, t = [(i, i, state) for i, state in enumerate("SMMT")]
    edges = {s: [(a, 1), (b, 1)], a: [(t, 1)], b: [(t, 1)], t: []}
    p = intervals([a, b], [s, a, b, t], edges, s, t)
    assert p(0, 0) == p(1, 1) == Fraction(1, 2)
    assert p(0, 1) == 0
    print(f"{graph_count} weighted grids, {mask_count} route masks, {deque_count} larger masks passed")


if __name__ == "__main__":
    main()
