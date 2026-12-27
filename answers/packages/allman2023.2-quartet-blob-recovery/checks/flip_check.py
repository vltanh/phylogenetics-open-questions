"""Independent checks of the flip construction and the displayed-tree risk bounds."""
from fractions import Fraction
from itertools import product

from planar_check import Polygon, fan, graph_trials, present_splits
from loci import bounds


def family(n, bits):
    hinges = tuple(2 * j + 3 for j in range(len(bits)))
    faces = fan(n, {0, *hinges})
    for i, b in zip(hinges, bits):
        if b:
            a, c, d = 2*i - 2, 2*i, 2*i + 1
            faces.remove((1, a, c))
            faces.remove((1, c, d))
            faces.update([(1, a, d), (a, c, d)])
    return Polygon(tuple(range(n)), tuple(sorted(faces)))


def choices(poly):
    """The retained left copy projects an odd position to the upper adjacent gap."""
    n = len(poly.order)
    _, arcs = poly.dual()
    by_leaf = [[] for i in poly.hybrids]
    for node, target in arcs:
        by_leaf[target - n - len(poly.faces)].append(node)
    for cuts in product(*by_leaf):
        yield tuple(2*i not in poly.faces[node - n] for i, node in zip(poly.hybrids, cuts))


def test_family(n, delta):
    q = (n - 3) // 2
    observed = {}
    supports = set()
    for bits in product([False, True], repeat=q):
        poly = family(n, bits)
        assert poly.hybrids == (0, *range(3, 2*q + 3, 2))
        scores = {}
        all_keys = set()
        assert len(poly.support()) <= 4 * (n + len(poly.hybrids) - 3)
        total = 0
        for w, rows in zip(choices(poly), graph_trials(poly), strict=True):
            keys = present_splits(poly.order, rows)
            all_keys.update(keys)
            for j, (bit, rare) in enumerate(zip(bits, w[1:])):
                assert ((2*j + 2, 2*j + 4) in keys) == (bit and rare)
            visible = (w, tuple(b and r for b, r in zip(bits, w[1:])))
            assert observed.setdefault(visible, rows) == rows
            count = sum(w[1:])
            mass = delta**count * (1-delta)**(q-count) / 2
            total += mass
            for row, code in rows.items():
                scores[row, code] = scores.get((row, code), 0) + mass
        assert total == 1 and min(scores.values()) >= delta
        assert all_keys == poly.support()
        supports.add(frozenset(all_keys))
    assert len(supports) == 2**q


def revelation_game(q, m, delta):
    prior_success = 0
    for history in product([False, True], repeat=q*m):
        seen = tuple(any(history[j*m:(j+1)*m]) for j in range(q))
        responses = {tuple(b and r for b, r in zip(bits, seen))
                     for bits in product([False, True], repeat=q)}
        choices = sum(history)
        mass = delta**choices * (1-delta)**(q*m-choices)
        prior_success += mass * len(responses) / (2**q)
    assert prior_success == (1 - (1-delta)**m/2)**q


if __name__ == "__main__":
    for probability in [Fraction(1, 3), Fraction(1, 8)]:
        for size in range(5, 11):
            test_family(size, probability)
            for alpha in (Fraction(1, 2), Fraction(1, 20), Fraction(1, 100)):
                limits = bounds(size, probability, alpha)
                low = limits["necessary_at_least"]
                high = limits["sufficient_at_most"]
                assert 0 <= low <= high
                assert 8 * size * (1-probability)**high <= alpha
                assert 8 * size * (1-probability)**(high-1) > alpha
                if low:
                    q = (size - 3) // 2
                    assert (1 - (1-probability)**(low-1)/2)**q < 1-alpha
        for bits in range(1, 4):
            for m in range(4):
                revelation_game(bits, m, probability)
    print("Flip witnesses, hidden switches, quartet margins and revelation probabilities passed.")
