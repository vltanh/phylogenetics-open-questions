"""Exact rational likelihood-ratio tests for Yang's three-taxon binary clock."""
from __future__ import annotations

import argparse
import json
from fractions import Fraction

Probability = tuple[Fraction, Fraction, Fraction]
HALF = Fraction(1, 2)
QUARTER = Fraction(1, 4)


def likelihood(n0: int, favored: int, other: int, probabilities: Probability) -> Fraction:
    constant, inside, outside = probabilities
    return constant**n0 * inside**favored * outside**other


def star_point(n0: int, m: int) -> Probability:
    total = n0 + m
    constant = max(QUARTER, Fraction(n0, total)) if total else QUARTER
    variable = (1 - constant) / 3
    return constant, variable, variable


def profile_points(n0: int, m: int, favored: int) -> list[Probability]:
    """Candidates on the three sides and, when feasible, in the triangle."""
    total = n0 + m
    if not total:
        return [star_point(n0, m)]
    other = m - favored
    on_zero_cross = max(QUARTER, Fraction(n0 + favored, 2 * total))
    on_zero_other = max(HALF, Fraction(n0, total))
    candidates = [
        star_point(n0, m),
        (on_zero_cross, on_zero_cross, HALF - on_zero_cross),
        (on_zero_other, 1 - on_zero_other, Fraction(0)),
    ]
    empirical = (Fraction(n0, total), Fraction(favored, total), Fraction(other, 2 * total))
    if empirical[0] >= empirical[1] >= empirical[2]:
        candidates.append(empirical)
    return candidates


def profile(n0: int, m: int, favored: int) -> Fraction:
    return max(likelihood(n0, favored, m - favored, p) for p in profile_points(n0, m, favored))


def uniform_tail(table: list[Fraction], threshold: Fraction, *, star: Fraction | None) -> Fraction:
    """Count the inclusive tail under iid uniform cherry labels."""
    if threshold == 1:
        return Fraction(1)

    m = len(table) - 1
    accepted = 0
    r = 0
    choose_m_h = 1
    choose_s_r = 1
    tail = 1 << m

    for h in range(m + 1):
        s = m - h
        target = threshold * (table[h] if star is None else star)
        while r <= s and table[r] < target:
            tail -= choose_s_r
            choose_s_r = choose_s_r * (s - r) // (r + 1)
            r += 1

        if star is not None and table[h] >= target:
            accepted += choose_m_h * (1 << s)
        elif r <= s:
            other_labelings = (1 << s) if 2 * r <= s + 1 else 2 * tail
            accepted += choose_m_h * other_labelings

        if s:
            down = choose_s_r * (s - r) // s if r < s else 0
            tail = (tail - (choose_s_r - down)) // 2
            choose_s_r = down
            choose_m_h = choose_m_h * s // (h + 1)

    return Fraction(accepted, 3**m)


def exact_tests(counts: tuple[int, int, int, int]) -> tuple[Fraction, ...]:
    if len(counts) != 4 or any(n < 0 for n in counts):
        raise ValueError("give four nonnegative integer counts")
    n0, *variable = counts
    m = sum(variable)
    table = [profile(n0, m, h) for h in range(m + 1)]
    maximum = table[max(variable)]
    star = likelihood(n0, 0, m, star_point(n0, m))
    return (
        uniform_tail(table, maximum / star, star=star),
        *(uniform_tail(table, maximum / table[observed], star=None) for observed in variable),
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("counts", type=int, nargs=4, metavar="COUNT", help="constant, then cherries 12, 23 and 31")
    parser.add_argument("--alpha", type=Fraction, default=Fraction(1, 20))
    args = parser.parse_args()
    if not 0 <= args.alpha <= 1:
        parser.error("alpha must be in [0,1]")
    if min(args.counts) < 0:
        parser.error("all counts must be nonnegative")
    p_values = exact_tests(tuple(args.counts))
    labels = ("star", "12", "23", "31")
    surviving = [label for label, value in zip(labels, p_values) if value > args.alpha]
    print(json.dumps({
        "counts": args.counts,
        "p_values": {label: {"exact": str(p), "decimal": float(p)} for label, p in zip(labels, p_values)},
        "confidence_set": surviving,
    }, indent=2))


if __name__ == "__main__":
    main()
