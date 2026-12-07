"""Three emitting states. Each regenerated block is M or D followed by I."""

from functools import cache
import random

from calibrate import AlignmentDAG, Bounds, Edge, Q, certify, predictive_mass_and_witness


@cache
def observation(x, y, correlated):
    if len(x) != len(y):
        return AlignmentDAG(2, ())
    edges = []
    for i, (a, b) in enumerate(zip(x, y)):
        match = Q(3, 8) if a == b else Q(1, 8)
        if not correlated:
            match = Q(1, 4)
        edges.extend((Edge(i, i + 1, match / 2, (0,), (i, i)),
                      Edge(i, i + 1, Q(1, 8), (1,))))
    edges.append(Edge(len(x), len(x) + 1, Q(1, 2), ()))
    return AlignmentDAG(len(x) + 2, edges)


def contract(bounds):
    pmin, rmin = bounds.lower
    pmax, rmax = bounds.upper
    lower = max(pmin, 1 - rmax), max(rmin, 1 - pmax)
    upper = min(pmax, 1 - rmin), min(rmax, 1 - pmin)
    if all(lo <= hi for lo, hi in zip(lower, upper)):
        return Bounds(lower, upper)
    return None


def raw_block(rng, p):
    """Exact draws from the normalized correlated example."""
    left, right = [], []
    while rng.randrange(2):
        a = rng.randrange(2)
        if rng.randrange(p.denominator) < p.numerator:
            b = a if rng.randrange(4) < 3 else 1 - a
        else:
            b = rng.randrange(2)
        left.append(str(a))
        right.append(str(b))
    return "".join(left), "".join(right)


def main():
    rng = random.Random(1917)
    raw = [raw_block(rng, Q(7, 8)) for _ in range(180)]
    mixture = tuple((Q(1, 4), (Q(k, 8), 1 - Q(k, 8))) for k in (1, 3, 5, 7))
    labels = ((0, 0),)
    box = Bounds((Q(1, 8), Q(1, 8)), (Q(7, 8), Q(7, 8)))
    for correlated in (True, False):
        target = observation("0", "0", correlated)
        evaluation = [observation(x, y, correlated) for x, y in raw]
        mass, witness = predictive_mass_and_witness(evaluation, mixture)
        decoder, intervals, counts = certify(
            target, evaluation, mass, Q(1, 20), box, 9, labels, contract
        )
        print(f"correlated={correlated} decoder={decoder} witness={witness} intervals={intervals} counts={counts}")


if __name__ == "__main__":
    main()
