"""Exact extinction and transfer tests for channels with closed classes."""
from fractions import Fraction as F
from itertools import combinations

from verify import census_laws, total_variation


def test(matrix, closed, b, levels):
    roots = range(len(matrix))
    survival = [F(i not in closed) for i in roots]
    history = []
    for depth in range(levels):
        laws = census_laws(matrix, b, depth)
        for i in roots:
            mass = F(0)
            for short, weight in laws[i].items():
                c = short + (b**depth - sum(short),)
                if any(c[j] for j in roots if j not in closed):
                    mass += weight
            assert mass == survival[i]
            assert mass <= total_variation(laws[i], laws[min(closed)])
        if len(closed) == 1:
            assert all(total_variation(laws[i], laws[min(closed)]) == survival[i]
                       for i in roots)
        if history:
            previous, hazards = history[-1]
            for i, j in combinations(roots, 2):
                assert total_variation(laws[i], laws[j]) <= total_variation(previous[i], previous[j])
            assert all(survival[i] <= hazards[i] for i in roots)
        history.append((laws, survival))
        survival = [1 - (1 - sum(p * x for p, x in zip(row, survival)))**b
                    for row in matrix]
    return history


def main():
    # A reducible complement can have a defective eigenvalue at extinction.
    a = F(1, 2)
    for p in (F(1, 3), a, F(2, 3)):
        laws = test(((p, 1-p, 0), (0, p, 1-p), (0, 0, 1)), {2}, 2, 5)
        assert laws[-1][1][0] > laws[-1][1][1] > 0
    # A closed pair with identical rows forgets in one generation.
    laws = test(((a, a, 0), (0, a, a), (0, a, a)), {1, 2}, 2, 5)
    for law, _ in laws[1:]:
        assert law[1] == law[2]
    # Distinct closed classes are separated at every depth.
    laws = test(((1, 0, 0), (a, 0, a), (0, 0, 1)), {0}, 2, 5)
    assert all(survival[2] == 1 for _, survival in laws)
    print("Exact survival recursion and consequences for closed classes verified.")


if __name__ == "__main__":
    main()
