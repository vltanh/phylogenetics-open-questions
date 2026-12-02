#!/usr/bin/env python3
"""Check the intersection walks with exact arithmetic and enumerated short alignments."""
from fractions import Fraction
from itertools import combinations, product
from math import lcm
from random import Random


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def gradient(f, ref):
    return ref[1] - f[1], ref[2] - f[2]


def score(f, p):
    return f[0] - dot(f[1:], p)


def profiles(a, b):
    grid = [[set() for _ in range(len(b) + 1)] for _ in range(len(a) + 1)]
    for i, j in product(range(len(a) + 1), range(len(b) + 1)):
        cell = grid[i][j]
        cell.add((0, 0, 0))
        if i:
            cell.update((r, s, t + 1) for r, s, t in grid[i - 1][j])
        if j:
            cell.update((r, s, t + 1) for r, s, t in grid[i][j - 1])
        if i and j:
            equal = a[i - 1] == b[j - 1]
            cell.update((r + equal, s + (not equal), t) for r, s, t in grid[i - 1][j - 1])
    return set().union(*(cell for row in grid for cell in row))


def walk(forms, first):
    """Select the optimizer on the inward side of each trial point."""
    x = Fraction(*first)
    previous = None
    positives = 0
    while True:
        value, _, a, b = max((b * x - a, -b, a, b) for a, b in forms)
        if value == 0:
            return x, positives
        assert value > 0 and b > 0
        potential = b * value
        if previous is not None:
            assert 4 * potential <= previous
        previous = potential
        positives += 1
        next_x = Fraction(a, b)
        assert next_x < x
        x = next_x


def direct_check(forms, best_coefficient_bound):
    competitors = [(a, b) for a, b in forms if b > 0]
    if not competitors:
        return
    first = max(competitors, key=lambda f: (f[1], -f[0]))
    expected = min(Fraction(a, b) for a, b in competitors)
    terminal, positives = walk(forms, first)
    assert terminal == expected
    if positives:
        assert 4 ** (positives - 1) <= best_coefficient_bound
    return positives


def vertices(forms, ref):
    lines = {(f[1] - ref[1], f[2] - ref[2], f[0] - ref[0]) for f in forms}
    lines.discard((0, 0, 0))
    lines.update({(1, 0, 0), (0, 1, 0)})
    found = set()
    for (a, b, c), (d, e, f) in combinations(lines, 2):
        z = a * e - b * d
        if z:
            x, y = Fraction(c * e - b * f, z), Fraction(a * f - c * d, z)
            if x >= 0 and y >= 0 and all(v * x + w * y >= k for v, w, k in lines):
                found.add((x, y))
    return found


def check_family(forms, size):
    rays = angles = max_ray = max_angle = 0
    for ref in forms:
        for p in vertices(forms, ref):
            q = lcm(p[0].denominator, p[1].denominator)
            assert 1 <= q <= 2 * size**2
            assert all(abs(q * x) <= 2 * size**2 for x in p)
            tight = {f for f in forms if score(f, p) == score(ref, p)}
            normals = {gradient(f, ref) for f in tight if f != ref}
            if p[0] == 0:
                normals.add((1, 0))
            if p[1] == 0:
                normals.add((0, 1))
            directions = {(sign * y, -sign * x) for x, y in normals for sign in (-1, 1)}
            for d in directions:
                if any(dot(gradient(f, ref), d) > 0 for f in tight):
                    continue
                assert all(abs(x) <= size for x in d)
                ray = set()
                for f in forms:
                    a = q * (score(ref, p) - score(f, p))
                    b = q * dot(gradient(f, ref), d)
                    assert a.denominator == 1 and 0 <= a <= 6 * size**3
                    assert abs(b) <= 4 * size**4
                    ray.add((int(a), b))
                result = direct_check(ray, 480 * size**15)
                if result is not None:
                    rays += 1
                    max_ray = max(max_ray, result)
                for w in ((-d[1], d[0]), (d[1], -d[0])):
                    angle = {(-dot(gradient(f, ref), w), -dot(gradient(f, ref), d)) for f in tight}
                    if any(a < 0 and b == 0 for a, b in angle):
                        continue
                    assert all(abs(a) <= 2 * size**2 and 0 <= b <= 2 * size**2 for a, b in angle)
                    result = direct_check(angle, 24 * size**8)
                    if result is not None:
                        angles += 1
                        max_angle = max(max_angle, result)
    return rays, angles, max_ray, max_angle


def main():
    generator = Random(1992)
    bound = 100
    for _ in range(2000):
        forms = {(generator.randint(-bound, bound), generator.randint(1, bound)) for _ in range(10)}
        forms.add((0, 0))
        direct_check(forms, bound**3 * (bound + 1))
    multistep = {(0, 0), (0, 1), (400, 10), (10_000, 100)}
    assert direct_check(multistep, 10_000 * 100**2 * 101) == 2

    words = ["".join(chars) for n in range(1, 5) for chars in product("01", repeat=n)]
    families = {(frozenset(profiles(a, b)), 1 + len(a) + len(b)) for a, b in product(words, repeat=2)}
    rays = angles = max_ray = max_angle = 0
    for family, size in families:
        nr, na, mr, ma = check_family(family, size)
        rays += nr
        angles += na
        max_ray = max(mr, max_ray)
        max_angle = max(ma, max_angle)
    assert rays > 0 and angles > 0
    print(f"2,000 generic affine families and {len(families)} alignment families")
    print(f"{rays} ray searches and {angles} angular searches against exact minimum ratios")
    print(f"Maximum positive trials for short alignments: {max_ray} ray, {max_angle} angular")


if __name__ == "__main__":
    main()
