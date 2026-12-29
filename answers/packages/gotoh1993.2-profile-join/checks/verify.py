"""Check the optimized boundary correction against gap runs in actual concatenations."""
from itertools import product
from random import Random
from profile_join import profile_join, one_column_join


def runs(columns, i, j):
    previous = (True, True)
    count = 0
    for mask in columns:
        current = (bool(mask & (1 << i)), bool(mask & (1 << j)))
        if not any(current):
            continue
        if current != previous and not all(current):
            count += 1
        previous = current
    return count


def age(columns, i):
    return next((d for d, mask in enumerate(columns) if mask & (1 << i)), len(columns))


def check(prefix, suffix, weights, cut):
    n = len(weights)
    expected = sum(weights[i] * weights[j] * (runs(prefix, i, j) + runs(suffix, i, j)
                    - runs(prefix + suffix, i, j)) for i in range(cut) for j in range(cut, n))
    rows = [(age(prefix[::-1], i), age(suffix, i), w) for i, w in enumerate(weights)]
    assert profile_join(rows[:cut], rows[cut:]) == expected, (prefix, suffix, rows)
    if len(suffix) == 1:
        fast = [(v == 0, u, w) for u, v, w in rows]
        order = lambda rs: sorted(rs, key=lambda r: r[1])
        assert one_column_join(order(fast[:cut]), order(fast[cut:])) == expected
    return expected


def histories(n, max_length):
    return [h for k in range(max_length + 1) for h in product(range(1 << n), repeat=k)]


def main():
    sides = histories(2, 3)
    for prefix, suffix in product(sides, repeat=2):
        check(prefix, suffix, [2, 7], 1)
    sides_group = histories(3, 2)
    for prefix, suffix in product(sides_group, repeat=2):
        check(prefix, suffix, [0, 3, 5], 2)
        check(prefix, suffix, [2, 3, 5], 1)
    # Strict directions, both crossed directions, one tie on each side, transparent double gaps.
    fixtures = [((1, 0), (0, 1), 14), ((2, 0), (0, 2), 14),
                ((1,), (2,), 0), ((2,), (1,), 0), ((3,), (1,), 0),
                ((1,), (3,), 0), ((0,), (1,), 0), ((1,), (0,), 0)]
    for p, s, expected in fixtures:
        assert check(p, s, [2, 7], 1) == expected
    rng = Random(1993)
    for _ in range(3000):
        n = rng.randrange(1, 11)
        make = lambda: tuple(rng.randrange(1 << n) for _ in range(rng.randrange(15)))
        check(make(), make(), [rng.randrange(8) for _ in range(n)], rng.randrange(n + 1))
    print(f'{len(sides)**2} pair joins, {2*len(sides_group)**2} group joins, '
          f'{len(fixtures)} boundary fixtures and 3000 randomized joins passed.')


if __name__ == '__main__':
    main()
