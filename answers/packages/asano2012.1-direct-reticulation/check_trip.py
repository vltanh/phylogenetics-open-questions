"""Independent comparison with removal of each potential strict ancestor."""
from fractions import Fraction
from itertools import product
import random

from check import explicit, all_small, random_graph
from trip import trip_keys, tripartition


def strict(g, drop):
    reachable = set()
    stack = [0]
    while stack:
        v = stack.pop()
        if v == drop or v in reachable:
            continue
        reachable.add(v)
        stack.extend(g["children"][v])
    return {x for i, x in enumerate(g["labels"]) if x is not None and i not in reachable}


def check(a, b):
    (x, _), (y, _) = trip_keys(a, b, 1)
    p, q = ([[s, strict(g, i)] for i, s in enumerate(explicit(g))] for g in (a, b))
    assert all((p[i] == q[j]) == (u == v) for i, u in enumerate(x) for j, v in enumerate(y))

    def charge(g, left, right, root):
        missed = [left[v] not in right[0 if root else 1:] for cs in g["children"] for v in cs]
        return Fraction(sum(missed), len(missed))

    if len(x) > 1 and len(y) > 1:
        for root in [False, True]:
            expected = (charge(a, p, q, root) + charge(b, q, p, root)) / 2
            assert tripartition(a, b, root) == expected


def main():
    for a, b in product(all_small(), repeat=2):
        if set(a["labels"]) - {None} == set(b["labels"]) - {None}:
            check(a, b)
    rng = random.Random(210759)
    for _ in range(100):
        a = random_graph(rng)
        labels = [x for x in a["labels"] if x is not None]
        rng.shuffle(labels)
        b = dict(a, labels=[labels.pop() if x is not None else None for x in a["labels"]])
        check(a, b)
    print("Paired keys agree with strict descendants from vertex removal.")


if __name__ == "__main__":
    main()
