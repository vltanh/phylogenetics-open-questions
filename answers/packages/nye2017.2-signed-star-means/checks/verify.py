"""Independent exact-arithmetic regression checks; these are not proofs."""
from fractions import Fraction as F
from itertools import product
from solver import solve, objective, distance


def main():
    checked = 0
    bounded = 0
    for weights in product(range(-2, 3), repeat=3):
        for radii in product(range(3), repeat=3):
            data = [(F(weights[j]), j, F(radii[j])) for j in range(3)]
            result = solve(3, data)
            checked += 1
            if result.kind == 'unbounded':
                continue
            bounded += 1
            candidates = list(result.points)
            if result.origin:
                candidates.append((0, F(0)))
            candidates.extend((j, F(11, 3)) for j in result.zero_rays)
            assert candidates
            assert all(objective(data, x) == result.minimum for x in candidates)
            for j in range(3):
                for k in range(25):
                    assert objective(data, (j, F(k, 4))) >= result.minimum
    for n in range(1, 51):
        t = F(1, n)
        p = solve(3, [(F(-1), 0, F(1)), (1+t, 1, F(1)), (1-t, 2, F(1))])
        m = solve(3, [(F(-1), 0, F(1)), (1-t, 1, F(1)), (1+t, 2, F(1))])
        assert p.points == ((1, 1+2*t),)
        assert m.points == ((2, 1+2*t),)
        assert distance(p.points[0], m.points[0]) == 2+4*t
    tie = solve(3, [(F(-1), 0, F(1)), (F(1), 1, F(1)), (F(1), 2, F(1))])
    assert tie.points == ((1, F(1)), (2, F(1)))
    print(f'Checked {checked} exact datasets ({bounded} bounded), all candidate values, '
          'a rational comparison grid, and 50 two-sided selector instances.')


if __name__ == '__main__':
    main()
