"""Tree refinement, exact finite decoder risks, and the sharp lattice prefactor."""

from fractions import Fraction
from itertools import combinations, product
from math import comb, exp, log, pi, sqrt


def splits(graph, n):
    full = (1 << n) - 1
    out = set()
    for x, y in graph:
        if x >= 0 or y >= 0:
            continue
        visited, todo = {y}, [x]
        while todo:
            v = todo.pop()
            if v in visited:
                continue
            visited.add(v)
            todo.extend(b if a == v else a for a, b in graph if a == v or b == v)
        mask = sum(1 << i for i in range(n) if i in visited)
        out.add(min(mask, full ^ mask))
    return frozenset(out)


def check_refinements():
    trees = [{(-1, 0), (-1, 1), (-1, 2)}]
    for n in range(3, 7):
        if n > 3:
            tip, join = n - 1, 2 - n
            trees = [(tree - {(a, b)}) | {(join, a), (join, b), (join, tip)}
                     for tree in trees for a, b in tree]
        all_splits = [splits(tree, n) for tree in trees]
        assert len(set(all_splits)) == len(trees)
        for full in all_splits:
            assert len(full) == n - 3
            for size in range(len(full) + 1):
                for subset in combinations(full, size):
                    candidates = sum(set(subset) <= other for other in all_splits)
                    assert (candidates == 1) == (size == n - 3)
        print(f"{n} taxa, {len(trees)} trees, every internal-split subfamily checked")


def mistake(counts):
    highest = max(counts)
    return Fraction(1) if counts[0] < highest else 1 - Fraction(1, counts.count(highest))


def complete_error(k, a):
    """Error conditional on k informative loci. Remaining two counts split evenly."""
    total = 0
    for i in range(k + 1):
        residual = k - i
        tie_loss = 0
        for j in range(residual + 1):
            counts = (i, j, residual - j)
            high = max(counts)
            # Multiply the error by six to handle all two- and three-way ties.
            num = 6 if i < high else 6 - 6 // counts.count(high)
            tie_loss += num * comb(residual, j)
        total += (comb(k, i) * a**i * (1-a)**residual) * tie_loss / (6 * 2**residual)
    return total


def error(m, q, a, by_count):
    return sum(comb(m, k) * q**k * (1-q)**(m-k) * by_count[k] for k in range(m + 1))


def check_channel():
    a, q = Fraction(3, 5), Fraction(4, 5)
    b = (1 - a) / 2
    alphabet = (0, 1, 2, 3)
    weights = (q*a, q*b, q*b, 1-q)
    small = [complete_error(k, a) for k in range(6)]
    for m in range(6):
        exact = 0
        for seq in product(alphabet, repeat=m):
            prob = Fraction(1)
            for x in seq:
                prob *= weights[x]
            exact += prob * mistake(tuple(seq.count(i) for i in range(3)))
        assert exact == error(m, q, a, small)
    print("All report words through five loci agree with the finite multinomial formula")
    a, q = float(a), float(q)
    b = (1 - a) / 2
    z = 1 - q*(sqrt(a) - sqrt(b))**2
    theta = log(a/b)/2
    variance = 2*q*sqrt(a*b)/z
    constant = 2 * (1/(exp(theta)-1) + 0.5) / sqrt(2*pi*variance)
    by_count = [complete_error(k, a) for k in range(201)]
    ratios = []
    for m in (50, 100, 200):
        actual = error(m, q, a, by_count)
        assert actual <= 2*z**m
        ratio = actual / (constant*z**m/sqrt(m))
        print(f"m={m:3d}, exact error {actual:.9g}, error/asymptotic {ratio:.6f}")
        ratios.append(ratio)
    assert 0.94 < ratios[-1] < 1.06


if __name__ == "__main__":
    check_refinements()
    check_channel()
