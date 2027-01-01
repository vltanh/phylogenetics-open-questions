"""Exact, finite checks of the ambiguity example, tree law and anchor simulation."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations_with_replacement, permutations, product
from math import prod

from decode import decode, hamming


def canonical(values):
    labels = {}
    return tuple(labels.setdefault(a, len(labels)) for a in values)


def rows(columns):
    return tuple(zip(*columns, strict=True))


def fibre_key(alignment):
    return tuple(map(tuple, hamming(alignment)))


def orbit(alignment):
    return tuple(sorted(canonical(c) for c in rows(alignment)))


def pair_counts(columns):
    return tuple(sum(c[i] != c[j] for c in columns)
                 for j in range(4) for i in range(j))


def star_column(values, r, u):
    return sum(prod((1 - u) * (a == b) + u / r for a in values)
               for b in range(r)) / r


def loss_witness():
    x = ((0, 0, 0, 0), (0, 0, 1, 1), (0, 1, 0, 1), (0, 1, 1, 0))
    y = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
    assert pair_counts(x) == pair_counts(y) == (2,) * 6
    for r in (2, 3, 4):
        alphabet = range(r)
        cols = sorted({canonical(c) for c in product(alphabet, repeat=4)})
        fibre = [v for v in combinations_with_replacement(cols, 4)
                 if pair_counts(v) == pair_counts(x)]
        assert orbit(rows(x)) in fibre and orbit(rows(y)) in fibre
        assert orbit(rows(x)) != orbit(rows(y))

        def likelihood(data, u):
            return prod(star_column(c, r, u) for c in data)

        a, b = Q(1, 12), Q(3, 4)
        lo, hi = sorted(likelihood(data, a) / likelihood(data, b) for data in (x, y))
        assert lo < hi
        odds = (lo + hi) / 2
        # Unnormalized Bayes losses for the two named observations in a single fibre.
        pairs = [(likelihood(data, a), odds * likelihood(data, b)) for data in (x, y)]
        assert sum(min(p) for p in pairs) < min(sum(v) for v in zip(*pairs, strict=True))


def quartet_emissions(r):
    """A rooted quartet with tips 0 and 1 attached to the left parent."""
    # Edge order is from the root towards the tips.
    parent = (0, 0, 1, 1, 2, 2)
    u = (Q(1, 3), Q(1, 2), Q(0), Q(1, 4), Q(0), Q(0))
    q = Counter()
    for x in product(range(r), repeat=7):
        q[x[3:]] += Q(1, r) * prod(
            (1 - v) * (x[p] == x[e + 1]) + v / r
            for e, (p, v) in enumerate(zip(parent, u, strict=True)))
    by_masks = Counter()
    for mask in product((0, 1), repeat=6):
        weight = prod(v if bit else 1 - v for v, bit in zip(u, mask, strict=True))
        if not weight:
            continue
        for palette in product(range(r), repeat=sum(mask) + 1):
            draws = iter(palette)
            x = [next(draws)]
            for p, bit in zip(parent, mask, strict=True):
                x.append(next(draws) if bit else x[p])
            by_masks[tuple(x[3:])] += weight * Q(1, r ** len(palette))
    assert q == by_masks and sum(q.values()) == 1
    for i in (0, 2):
        for earlier in ([()] if i == 0 else [(v,) for v in range(r)]):
            matched = [(x[i], p) for x, p in q.items() if x[:len(earlier)] == earlier]
            for a in range(r):
                assert sum(p for letter, p in matched if letter == a) >= (
                    Q(1, 3 * r) * sum(p for _, p in matched))
    for z in range(r):
        result = Counter()
        for x, p in q.items():
            y = tuple(z if a == x[0] else x[0] if a == z else a for a in x)
            result[y] += p
        assert result == Counter({x: r * p for x, p in q.items() if x[0] == z})
    for sigma in permutations(range(r)):
        assert all(p == q[tuple(sigma[a] for a in x)] for x, p in q.items())


def small_fibres():
    # All binary site partitions on four labelled leaves at the example length.
    columns = [(0, *c) for c in product(range(2), repeat=3)]
    fibres = defaultdict(list)
    for v in combinations_with_replacement(columns, 4):
        fibres[pair_counts(v)].append(v)
    assert any(len(f) > 1 for f in fibres.values())
    for r in (2, 3, 4):
        for k in (1, 2):
            data = list(product(range(r), repeat=k))
            # Repeat arbitrary rows, as happens on zero-length terminal edges.
            data += data[::2]
            counts = fibre_key(data)
            reconstructed = decode(counts, k, r)
            assert orbit(data) == orbit(reconstructed)
            assert fibre_key(reconstructed) == counts


if __name__ == "__main__":
    loss_witness()
    small_fibres()
    for states in (2, 3, 4):
        quartet_emissions(states)
    print("Exact fibres, likelihood separation, refreshes and anchor laws verified.")
