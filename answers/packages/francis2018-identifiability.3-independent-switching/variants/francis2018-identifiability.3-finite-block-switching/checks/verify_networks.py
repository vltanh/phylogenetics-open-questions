"""Exercise graph and named-rate recovery on labelled tree-child networks."""

from collections import deque
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import prod

from tree_child import (
    assignment_data,
    canonical,
    decode_lengths,
    expand,
    pair_means,
    recover_graph,
    recover_named,
    unpack,
)
from verify import rooted_tree_emissions


def networks(n):
    """Enumerate legal cherry expansions with a fixed leaf bound."""
    taxa = set(range(n))
    todo = deque(
        expand(frozenset(), x, y, False) for x, y in combinations(sorted(taxa), 2)
    )
    seen = set()
    while todo:
        g = todo.popleft()
        key = canonical(g)
        if key in seen:
            continue
        seen.add(key)
        parents, children, leaves, root, _ = unpack(g)
        if leaves == taxa:
            yield g
        for x, y in product(leaves, taxa - leaves):
            todo.append(expand(g, x, y, False))
        for x, y in permutations(leaves, 2):
            (parent,) = parents[y]
            if (
                parent != root
                and len(parents[parent]) == 1
                and all(len(parents[u]) == 1 for u in children[parent])
            ):
                todo.append(expand(g, x, y, True))


def adjacent(distances, rates, z):
    """Generate independent switch masks instead of kernel entries."""
    table = {pair: Q(0) for pair in next(iter(distances.values()))}
    for mask in distances:
        weight = prod(
            (p if b else 1 - p for b, p in zip(mask, rates, strict=True)), start=Q(1)
        ) / len(distances)
        for before, d in distances.items():
            after = tuple(i ^ j for i, j in zip(before, mask, strict=True))
            for xy in table:
                table[xy] += weight * z ** (d[xy] + distances[after][xy])
    return table


def binary_emission_test(g, z, rates):
    """Sum hidden mutation states before measuring the pair moments."""
    parents, _, leaves, _, depth = unpack(g)
    letters = list(product((0, 1), repeat=len(leaves)))
    order, _, distances = assignment_data(g)
    moments = {}
    for bits in distances:
        removed = set()
        for bit, v in zip(bits, order, strict=True):
            w, u = sorted(parents[v], key=lambda j: (depth[j], j))
            removed.add((w if bit == 0 else u, v))
        row = rooted_tree_emissions(g - removed, sorted(leaves), (1 - z) / 2)
        moments[bits] = {
            xy: sum(
                p * (1 if state[xy[0]] == state[xy[1]] else -1)
                for p, state in zip(row, letters, strict=True)
            )
            for xy in distances[bits]
        }
        assert all(moments[bits][xy] == z**k for xy, k in distances[bits].items())
    expected = adjacent(distances, rates, z)
    recovered = recover_named(g, z, pair_means(distances, z), expected)
    assert tuple(recovered.values()) == rates


def check(g, n, test_emission):
    order, landmarks, distances = assignment_data(g)
    assert len(order) <= n - 2
    for i, (xy, short) in enumerate(landmarks):
        for bits, d in distances.items():
            assert d[xy] == short if bits[i] == 0 else d[xy] > short
            for j in range(i + 1, len(order)):
                other = bits[:j] + (1 - bits[j],) + bits[j + 1 :]
                assert distances[other][xy] == d[xy]
    R = n - 2
    profile = pair_means(distances, Q(1, 2**R + 1))
    graph = recover_graph(profile, R)
    assert canonical(g) == canonical(graph)
    d = max(1, 2**R // 2)
    for z in (Q(d, d + 1), Q(d + 1, d + 2), Q(99, 100)):
        decoded = recover_graph(pair_means(distances, z), R, z)
        assert canonical(g) == canonical(decoded)
    z = Q(3, 5)
    means = pair_means(distances, z)
    for rates in product((Q(0), Q(1, 2), Q(2, 3), Q(1)), repeat=len(order)):
        recovered = recover_named(g, z, means, adjacent(distances, rates, z))
        assert tuple(recovered.values()) == rates
    if test_emission:
        binary_emission_test(g, z, tuple(Q(i + 1, i + 2) for i in range(len(order))))
    return tuple(sorted(profile.items()))


def test_histograms():
    for N in (1, 2, 4, 8):
        for z in {Q(a, b) for b in range(2, 12) for a in range(1, b)}:
            a, b = z.numerator, z.denominator
            if a + b <= N:
                assert a * z**2 + (N - a - b) * z**3 + b * z**4 == N * z**3
                try:
                    decode_lengths(z**3, N, 4, z)
                except ValueError:
                    continue
                raise AssertionError("The decoder accepted an ambiguous grid.")
            for i in range(N + 1):
                for j in range(N - i + 1):
                    for k in range(N - i - j + 1):
                        counts = {2: i, 3: j, 4: k, 5: N - i - j - k}
                        value = sum(v * z**d for d, v in counts.items()) / N
                        assert decode_lengths(value, N, 5, z) == counts
    print("Rational fidelity recovery and count collisions passed.")


def main():
    test_histograms()
    for n in range(2, 5):
        seen = set()
        tested = set()
        for g in networks(n):
            r = len(assignment_data(g)[0])
            profile = check(g, n, r not in tested)
            assert profile not in seen
            seen.add(profile)
            tested.add(r)
        assert tested == set(range(n - 1))
        print(
            f"Passed complete expansion search at {n} leaves ({len(seen)} distinct profiles)."
        )
    g = expand(frozenset(), 0, 1, False)
    for step in [
        (0, 2, False),
        (2, 3, False),
        (3, 4, False),
        (1, 3, True),
        (3, 2, True),
        (2, 0, True),
    ]:
        g = expand(g, *step)
    check(g, 5, False)
    print("Passed nested reticulations with mixed endpoint and half rates.")


if __name__ == "__main__":
    main()
