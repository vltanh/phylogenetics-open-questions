"""Check both grid conventions on every small integer-valued depth vector in the test set."""
from fractions import Fraction as F
from itertools import product


def interpolate(values, t):
    intervals = len(values) - 1
    i = min(int(t * intervals), intervals - 1)
    frac = t * intervals - i
    return (1 - frac) * values[i] + frac * values[i + 1]


def main():
    count = 0
    for n in range(1, 6):
        for depths in product(range(3), repeat=n):
            padded = (0, *depths, 0)
            original = (0, *depths)
            for j in range(4 * n + 1):
                t = F(j, 4 * n)
                new_t = t * F(n, n + 1)
                assert interpolate(padded, new_t) == interpolate(original, t)
                assert abs(new_t - t) <= F(1, n + 1)
                count += 1
    print(f"{count} exact rational grid and displacement checks passed.")


if __name__ == "__main__":
    main()
