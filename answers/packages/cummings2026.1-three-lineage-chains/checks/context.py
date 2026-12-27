"""Check fixed-stem readings by summing independent labeled genealogies."""

from fractions import Fraction as Q

from independent_audit import ordered
from response import C, D, E, HALF, complete, middle, route, summarize


def join(law, outsiders):
    return {ordered(t + u): a*b for t, a in law.items() for u, b in outsiders.items()}


def fixed_probes(chain, lower, upper, side):
    # A pair of outsiders may coalesce before meeting the descendants.
    two = route({(0, 1): Q(1)}, (lower,) + chain + (upper,))
    outside3 = route({(2, 3, 4): Q(1)}, (side,))
    law2 = complete(join(two, outside3))
    incompatible = sum(w for cherries, w in law2.items()
                       if (0, 2) in cherries or (1, 3) in cherries)
    three = route({(0, 1, 2): Q(1)}, (lower,) + chain + (upper,))
    outside2 = route({(3, 4): Q(1)}, (side,))
    law3 = complete(join(three, outside2))
    no_internal = sum(w for cherries, w in law3.items()
                      if all(max(pair) > 2 for pair in cherries))
    return incompatible, no_internal


def middle_probe(chain, lower, upper):
    four = route({(0, 1, 2, 3): Q(1)}, (lower,) + chain + upper)
    return middle(complete(join(four, {(4,): Q(1)})), 4)


def check():
    for lower, upper, side in ((HALF, Q(3, 5), Q(2, 7)), (Q(2, 3), HALF, HALF)):
        alpha, beta = fixed_probes((), lower, upper, side)
        assert alpha > 0 and beta > 0
        for chain in ((C,), (E, HALF, D), (D, HALF, E), (C, upper, D, side, E)):
            a, b, d, c = summarize(chain)
            assert fixed_probes(chain, lower, upper, side) == (alpha*a, beta*b)
            for above in ((upper,), (upper, C, side), (upper, E, HALF, D)):
                q = middle_probe((), Q(1), above)-Q(1, 3)
                reference = middle_probe((), lower, above)
                assert middle_probe(chain, lower, above) == reference + lower**6*(c+(d-1)*q)
                eps = Q(1, 100)
                assert c - eps*q + (d+eps)*q == c+d*q
    print("Fixed-stem probabilities and calibrated readings agree.")


if __name__ == "__main__":
    check()
