"""Compare the arithmetic implementations on one reproducible TKF91 pair."""
from collections import Counter
from fractions import Fraction
from platform import machine, python_version
from statistics import median
from time import perf_counter

from verify import grid_mass, histogram_mass, tkf_parameters


def timings(calculate, repeats=5):
    values, durations = [], []
    for _ in range(repeats):
        start = perf_counter()
        values.append(calculate())
        durations.append(perf_counter() - start)
    assert all(value == values[0] for value in values)
    return values[0], median(durations)


def main():
    source, target = "A" * 150, "ABBABBA" * 22
    equilibrium = {"A": Fraction(1, 3), "B": Fraction(2, 3)}
    b, d, weights = tkf_parameters(Fraction(1, 2), Fraction(3, 4), equilibrium)
    counts = Counter(target)
    row = {letter: weights["A", letter] for letter in counts}
    fast, fast_time = timings(lambda: histogram_mass(len(source), counts, b, d, row))
    grid, grid_time = timings(lambda: grid_mass(source, target, b, d, weights))
    assert fast == grid
    print(f"Python {python_version()} ({machine()}), exact rational arithmetic")
    print(f"Median of five grid evaluations: {grid_time:.4f} seconds")
    print(f"Median of five coefficient evaluations: {fast_time:.4f} seconds")


if __name__ == "__main__":
    main()
