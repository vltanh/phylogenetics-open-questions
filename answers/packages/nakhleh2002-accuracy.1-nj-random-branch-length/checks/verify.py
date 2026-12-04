from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, log, prod


def histories(active, n, parents=(), rooted_cherries=0):
    if len(active) == 1:
        yield parents, rooted_cherries
        return
    event = n - len(active) + 1
    for i, j in combinations(range(len(active)), 2):
        pair = (active[i], active[j])
        next_active = tuple(active[k] for k in range(len(active)) if k not in (i, j))
        yield from histories(next_active + (event,), n,
                             parents + tuple((child, event) for child in pair if child > 0),
                             rooted_cherries + (max(pair) < 0))


def parent_probability(n, child, parent):
    remaining_after_child = n - child
    return F(2 * (n - parent), remaining_after_child * (remaining_after_child - 1))


def check_ranked_law():
    counted = 0
    for n in range(4, 8):
        parent_counts = Counter()
        cherry_counts = Counter()
        count = prod(comb(j, 2) for j in range(2, n + 1))
        for parents, cherries in histories(tuple(range(-n, 0)), n):
            parent_counts.update(parents)
            cherry_counts[cherries] += 1
        assert sum(cherry_counts.values()) == count
        for child in range(1, n - 1):
            for parent in range(child + 1, n):
                assert F(parent_counts[child, parent], count) == parent_probability(n, child, parent)
        mean = sum(F(m * freq, count) for m, freq in cherry_counts.items())
        variance = sum(F(freq, count) * (m - mean) ** 2 for m, freq in cherry_counts.items())
        assert mean == F(n, 3)
        assert variance == (F(2, 45) * n if n >= 5 else F(2, 9))
        counted += count
    print(f"Parent probabilities and cherry moments checked on {counted} ranked histories.")


def binomial_tail(n, at_least, p):
    return sum(F(comb(n, i)) * p ** i * (1 - p) ** (n - i)
               for i in range(at_least, n + 1))


def check_fixed_age():
    for n, w in product((5, 6, 9, 12, 20, 32), (F(1, 1000), F(1, 40), F(1, 5), F(1, 2))):
        count = n - 2
        beta_cdfs = {j: binomial_tail(count, j, w) for j in range(1, count + 1)}
        mean = F(0)
        for child in range(1, n - 1):
            # An ordered uniform gap with rank difference g has Beta(g, count + 1 - g) law.
            nonroot_candidates = sum(beta_cdfs[parent - child]
                                     for parent in range(child + 1, n - 1))
            assert nonroot_candidates <= count * w
            for parent in range(child + 1, n):
                gap = parent - child if parent < n - 1 else count + 1 - child
                mean += parent_probability(n, child, parent) * beta_cdfs[gap]
        bound = n * float(w) * (3 + 2 * log(1 / (2 * float(w))))
        assert float(mean) <= bound
    print("Exact uniform-age short-edge expectations obey the stated bound.")


def check_waiting_times():
    for n in range(4, 19):
        for child in range(1, n - 1):
            for laplace in (F(1, 2), F(1), F(2), F(5)):
                value = sum(parent_probability(n, child, parent) *
                            prod(F(j) / (j + laplace)
                                 for j in range(n - parent + 1, n - child + 1))
                            for parent in range(child + 1, n))
                assert value == 2 / (2 + laplace)
    print("Waiting-time transform agrees exactly with the constant-lineage hazard.")


def matchings(taxa):
    if not taxa:
        yield ()
        return
    first, *rest = taxa
    yield from matchings(tuple(rest))
    for second in rest:
        for tail in matchings(tuple(k for k in rest if k != second)):
            yield ((first, second), *tail)


def check_row_classes():
    for sizes in ((2, 2, 2), (3, 2, 1), (3, 3), (6,)):
        classes = []
        for size in sizes:
            start = sum(map(len, classes))
            classes.append(tuple(range(start, start + size)))
        maps = tuple(tuple(t for cell in cells for t in cell)
                     for cells in product(*(permutations(cell) for cell in classes)))
        choices = tuple(matchings(tuple(range(sum(sizes)))))
        for true_cherries in choices:
            counts = Counter(tuple(sorted((perm[x], perm[y])))
                             for perm in maps for x, y in true_cherries)
            for inferred_cherries in choices:
                assert sum(counts[e] for e in inferred_cherries) <= len(classes) * len(maps)
    print("Identical-row matching bound checked on finite permutation orbits.")


def check_gamma_inverse():
    for beta, distance in product((F(1, 8), F(1, 5), F(1, 3)), (F(1, 100), F(3, 4), F(8))):
        alpha = 1 - 2 * beta
        s1 = 1 / (1 + 2 * (alpha + beta) * distance)
        s2 = 1 / (1 + 4 * beta * distance)
        reconstructed = (1 / s1 - 1) / 2 + (1 / s2 - 1) / 4
        assert reconstructed == distance
    print("Shape-one K2P+Gamma distance correction checked exactly.")


if __name__ == "__main__":
    check_ranked_law()
    check_fixed_age()
    check_waiting_times()
    check_row_classes()
    check_gamma_inverse()
