"""Exhaustive specification checks on small complete Tuffley posets.

Unlike the solver, the oracle enumerates every candidate rank-zero lower
partition. Input forests are all compatible split systems on all set partitions.
"""
from itertools import combinations, product
from solver import Forest, solve, verify_certificate


def partitions(xs):
    if not xs:
        yield ()
        return
    x, *tail = xs
    for p in partitions(tail):
        yield (frozenset([x]),) + p
        for i, block in enumerate(p):
            yield p[:i] + (block | {x},) + p[i+1:]


def compatible_systems(block):
    xs = sorted(block)
    if not xs:
        yield ()
        return
    splits = []
    for k in range(1, len(xs)):
        for subset in combinations(xs, k):
            a = frozenset(subset)
            if xs[0] in a:
                splits.append((a, block - a))
    for mask in range(1 << len(splits)):
        chosen = tuple(s for i, s in enumerate(splits) if mask >> i & 1)
        if all(any(not u & v for u, v in ((a,c),(a,d),(b,c),(b,d)))
               for (a,b), (c,d) in combinations(chosen, 2)):
            yield chosen


def all_forests(xs):
    for p in partitions(xs):
        for systems in product(*(tuple(compatible_systems(b)) for b in p)):
            yield Forest(p, tuple(s for system in systems for s in system))


def admissible(p, forests):
    return all(all(any(b <= c for c in f.components) for b in p)
               and all(not f.same_component(a,b) or f.separates(a,b)
                       for a,b in combinations(p, 2)) for f in forests)


def check(xs, family, ps):
    expected = [p for p in ps if admissible(p, family)]
    result = solve(xs, list(family))
    assert verify_certificate(xs, list(family), result)
    assert result["exists"] == bool(expected), (xs, family, expected, result)
    if expected:
        output = tuple(map(frozenset, result["partition"]))
        assert all(all(any(b <= c for c in p) for b in output) for p in expected)
        reverse = solve(xs, list(reversed(family)), reverse=True)
        assert set(map(frozenset, reverse["partition"])) == set(output)
    else:
        reverse = solve(xs, list(reversed(family)), reverse=True)
        assert not reverse["exists"]
        assert verify_certificate(xs, list(reversed(family)), reverse)


def main():
    total = 0
    for n in range(1,5):
        xs = list(range(n))
        forests = list(all_forests(xs))
        ps = tuple(partitions(xs))
        for family in product(forests, repeat=2):
            check(xs, family, ps)
            total += 1
        print(f"n={n}: {len(forests)} forests; {len(forests)**2} ordered pairs verified")
    xs = list(range(3))
    forests = list(all_forests(xs))
    ps = tuple(partitions(xs))
    for family in product(forests, repeat=3):
        check(xs, family, ps)
        total += 1
    print(f"n=3: {len(forests)**3} ordered triples verified")
    # Empty input and empty taxon set are included in the mathematical theorem.
    check([], [], ((),))
    check([0,1,2,3], [], tuple(partitions([0,1,2,3])))
    print(f"PASS: {total} families, plus both empty cases; witnesses and obstructions replayed")


if __name__ == "__main__":
    main()
