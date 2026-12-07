"""Exercise Lemma 3 by checking whole 24-element quartet-stabilizer orbits."""
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from trees import quartet
from verify import cat


def inverse(matrix, p):
    """Gauss-Jordan over the prime field."""
    rows = [list(row) + [int(i == j) for j in range(4)]
            for i, row in enumerate(matrix)]
    for col in range(4):
        pivot = next(i for i in range(col, 4) if rows[i][col] % p)
        rows[col], rows[pivot] = rows[pivot], rows[col]
        scale = pow(rows[col][col], -1, p)
        rows[col] = [a * scale % p for a in rows[col]]
        for i in range(4):
            if i != col:
                c = rows[i][col]
                rows[i] = [(a - c*b) % p for a,b in zip(rows[i], rows[col])]
    return [row[4:] for row in rows]


def multiply(v, m, p):
    return tuple(sum(a*b for a,b in zip(v,col)) % p for col in zip(*m))


def restrict(tree, labels):
    """Restrict a rooted tree and relabel surviving leaves with integer labels."""
    if isinstance(tree, int):
        return labels.get(tree)
    left, right = (restrict(child, labels) for child in tree)
    if left is None:
        return right
    if right is None:
        return left
    return left, right


def check(n, p):
    points = [(1,x,x*x % p,x**3 % p) for x in range(n)]
    # Attach the lexicographically ordered noncurve leaves on one side of a
    # root. The selected subtree on the moment-curve leaves has a prescribed
    # nontrivial binary shape, with integer labels at its leaves.
    original = (cat(range(3)), cat(range(3, n)))
    curve = {point:i for i,point in enumerate(points)}

    def topology(images):
        surviving = {curve[point]:i for i,point in enumerate(images) if point in curve}
        inside = restrict(original, surviving)
        outside = [i for _,i in sorted((point,i) for i,point in enumerate(images)
                                       if point not in curve)]
        if not outside:
            return inside
        return cat(outside) if inside is None else (inside, cat(outside))

    assert all(quartet(topology(points), Q) == quartet(original, Q)
               for Q in combinations(range(n), 4))
    orbits = 0
    for Q in combinations(range(n), 4):
        basis = [points[i] for i in Q]
        inverse_basis = inverse(basis, p)
        coordinates = [multiply(x, inverse_basis, p) for x in points]
        for shift in (0, 1, 2):
            counts = Counter()
            for permuted in permutations(basis):
                images = [multiply(c, permuted, p) for c in coordinates]
                # Three translates sample three full stabilizer orbits.
                images = [(u,(x+shift) % p,(y+2*shift) % p,z) for u,x,y,z in images]
                assert len(set(images)) == n
                assert all(u == 1 for u,_,_,_ in images)
                counts[quartet(topology(images), Q)] += 1
            assert sorted(counts.values()) == [8,8,8]
            orbits += 1
    print(f'{n} taxa, field order {p}, {orbits} full 24-map orbits balanced')


if __name__ == '__main__':
    for n, p in ((5, 5), (6, 7), (7, 7), (8, 11)):
        check(n, p)
