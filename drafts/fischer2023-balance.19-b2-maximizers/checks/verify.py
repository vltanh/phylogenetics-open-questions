"""Independent checks by enumeration of tree shapes, subset orbits and depth matrices."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product
from math import comb, factorial
from counts import arbitrary, binary


@cache
def shapes(n, binary_only):
    if n == 1:
        return ((),)
    items = [(size, t) for size in range(1, n) for t in shapes(size, binary_only)]

    def forests(start, left, chosen):
        if left == 0:
            if len(chosen) >= 2 and (not binary_only or len(chosen) == 2):
                yield tuple(chosen)
            return
        if binary_only and len(chosen) == 2:
            return
        for i in range(start, len(items)):
            size, t = items[i]
            if size > left:
                break
            yield from forests(i, left-size, chosen + [t])

    return tuple(forests(0, n, []))


def leaf_paths(t, depth=0, den=1):
    if not t:
        yield depth, den
    for child in t:
        yield from leaf_paths(child, depth+1, den*len(t))


def matrix_orbits(k, r):
    # Literal labelled array sum, reduced to its off-diagonal entries.
    pairs = list(combinations(range(k), 2))
    actions = [[pairs.index(tuple(sorted((perm[i],perm[j])))) for i,j in pairs]
               for perm in permutations(range(k))]
    triples = [[pairs.index(p) for p in combinations(triple, 2)]
               for triple in combinations(range(k), 3)]
    total = 0
    for row in product(range(r), repeat=len(pairs)):
        if set(row) != set(range(r)):
            continue
        if any(sorted(row[v] for v in triple)[0] != sorted(row[v] for v in triple)[1]
               or len({row[v] for v in triple}) != 2 for triple in triples):
            continue
        total += sum(all(row[t] == row[u] for t, u in enumerate(a)) for a in actions)
    assert total % factorial(k) == 0
    return total // factorial(k)


def check():
    narb = nbin = 0
    for n in range(1, 13):
        trees = shapes(n, False)
        narb += len(trees)
        heights = Counter()
        for t in trees:
            paths = list(leaf_paths(t))
            if all(den == n for _, den in paths):
                heights[max(h for h, _ in paths)] += 1
        assert sum(heights.values()) == arbitrary(n)
        for h in range(n+1):
            assert sum(v for d,v in heights.items() if d <= h) == arbitrary(n,h)
    for n in range(1, 19):
        values = []
        for t in shapes(n, True):
            values.append(sum(Fraction(d, den) for d, den in leaf_paths(t)))
        nbin += len(values)
        assert values.count(max(values)) == binary(n)
    for k in range(1, 5):
        coeff = [matrix_orbits(k, r) for r in range(k)]
        for h in range(1, 9):
            if k <= 2**(h-1):
                assert binary(2**h+k) == sum(comb(h,r)*v for r,v in enumerate(coeff))
    assert binary(2**1000+3) == 499500
    assert [arbitrary(n) for n in (1,4,8,12,16,24,32,48)] == [1,2,5,13,22,151,334,15591]
    print(f"Unrestricted shapes enumerated through n=12: {narb}")
    print(f"Binary shapes enumerated through n=18: {nbin}")
    print("Height cumulatives, direct binary entropy maxima, and fixed-depth-matrix sums passed.")


if __name__ == "__main__":
    check()
