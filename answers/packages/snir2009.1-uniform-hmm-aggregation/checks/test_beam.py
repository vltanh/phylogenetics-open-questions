"""Exact state enumeration and conditional tree checks for the beam implementation."""

from fractions import Fraction as F
from itertools import pairwise, product
from random import Random

from beam import optimize, scan
from mosaic import DNA, Mosaic, demo, gadget


class FiniteModel:
    """Dense rows can change independently at each site."""

    def __init__(self, n, length, rng):
        self.length = length
        self.size = n

        def simplex():
            entries = [rng.randint(1, 7) for _ in range(n)]
            return {i: F(p, sum(entries)) for i, p in enumerate(entries)}

        self.initial = simplex()
        self.rows = [[simplex() for _ in range(n)] for _ in range(length)]
        self.obs = [[F(rng.randint(0, 8), 8) for _ in range(n)] for _ in range(length)]

    def seed(self, width):
        return dict(list(self.initial.items())[:width])

    def bounds(self, site):
        return min(self.obs[site]), max(self.obs[site])

    def row(self, site, x):
        return self.rows[site][x]

    def emit(self, site, x):
        return self.obs[site][x]


def path_mass(model, seq):
    p = model.seed(model.size)[seq[0]] * model.emit(0, seq[0])
    for i in range(1, len(seq)):
        p *= model.row(i, seq[i - 1]).get(seq[i], 0) * model.emit(i, seq[i])
    return p


def retained_paths(model, width):
    # Select on literal prefix sums without the forward recursion.
    keep = set(model.seed(width))
    paths = {(x,) for x in keep}
    for i in range(1, model.length):
        mass = {}
        for seq in paths:
            mass[seq[-1]] = mass.get(seq[-1], 0) + path_mass(model, seq)
        keep = set(sorted(mass, key=lambda x: (-mass[x], x))[:width])
        paths = {
            seq + (y,)
            for seq in paths
            if seq[-1] in keep
            for y, p in model.row(i, seq[-1]).items()
            if p
        }
    return paths


def compare(model):
    states = range(model.size)
    paths = {p: path_mass(model, p) for p in product(states, repeat=model.length)}
    truth = sum(paths.values())

    def counts(path_set, normalizer):
        c = {}
        for seq in path_set:
            for x, y in pairwise(seq):
                c[x, y] = c.get((x, y), 0) + paths[seq] / normalizer
        return c

    for width in range(1, model.size + 1):
        beam = scan(model, width)
        restricted = retained_paths(model, width)
        assert beam.kept == sum(paths[p] for p in restricted)
        assert beam.kept <= beam.lower <= truth <= beam.upper
        if width == model.size:
            assert truth == beam.kept == beam.lower == beam.upper
        assert beam.path in restricted
        assert paths[beam.path] == beam.path_mass == max(paths[p] for p in restricted)
        if beam.global_path:
            assert beam.path_mass == max(paths.values())
        if beam.kept:
            assert beam.posterior_error >= (truth - beam.kept) / truth
            restricted_counts = counts(restricted, beam.kept)
            exact_counts = counts(paths, truth)
            for xy in product(states, repeat=2):
                weight = beam.counts.get(xy, 0)
                assert weight == restricted_counts.get(xy, 0)
                assert (
                    abs(weight - exact_counts.get(xy, 0)) <= (model.length - 1) * beam.posterior_error
                )
        else:
            assert beam.counts is None and beam.posterior_error is None
    return truth


def check_gadget():
    def trans(a, b, f):
        return (1 + 3 * f) / 4 if a == b else (1 - f) / 4

    for s in (2, 3):
        f = F(4, 5)
        for trip in product(DNA, repeat=3):
            x, y, z = trip
            vectors = gadget(trip, f, s)
            for i, root in enumerate(DNA):
                # Keep the main-tree nodes at depths one and s, and both endpoints
                # of the zero-time arc. The transfer fixes the recipient label.
                common = [
                    (
                        trans(root, d, f**s)
                        * trans(d, x, f ** (4 - s))
                        * trans(root, v, f)
                        * trans(v, y, f**3),
                        d,
                        v,
                    )
                    for d, v in product(DNA, repeat=2)
                ]
                plain = sum(
                    w * trans(v, h, f ** (s - 1)) * trans(h, z, f ** (4 - s))
                    for w, d, v in common
                    for h in DNA
                )
                transfer = sum(w * trans(d, z, f ** (4 - s)) for w, d, v in common)
                assert [plain, transfer] == [vec[i] for vec in vectors]


def check():
    rng = Random(41217)
    for n in (1, 2, 3, 4):
        for length in (1, 2, 3, 4):
            model = FiniteModel(n, length, rng)
            compare(model)
            model.obs[-1] = [F(0)] * n
            assert compare(model) == 0
    for _ in range(8):
        menu = {str(n): FiniteModel(n, 3, rng) for n in (2, 3, 4)}
        scores = {k: compare(model) for k, model in menu.items()}
        for limit in (1, 2, None):
            result = optimize(menu, 1, limit)
            assert max(scores.values()) - scores[result.name] <= result.gap
            if limit is None:
                assert result.certified
    bad = FiniteModel(2, 2, rng)
    bad.rows[1][0] = {0: F(1, 3)}
    try:
        scan(bad, 2)
    except ValueError:
        pass
    else:
        raise AssertionError("Accepted a row below unit mass.")
    check_gadget()
    for transfers in ((), (0,), (0, 2)):
        model = Mosaic(["ACGTTCCAA", "TTTCCCCGA", "CAAAAACCG"], transfers)
        compare(model)
        change = model.refit(scan(model, 2))
        compare(change)
        for i in range(model.length):
            lo, hi = model.bounds(i)
            for x in range(model.size):
                assert lo <= model.emit(i, x) <= hi
    result = demo()
    assert result["certified"] and result["selected"] == "transition"
    assert result["path_certified"] and result["path"] == (0,) * 3 + (1,) * 6
    assert result["strict_gain"] and result["posterior_below_0.008"]
    assert result["emission_calls"] < result["full_emission_table_entries"]
    return result


if __name__ == "__main__":
    print(check())
