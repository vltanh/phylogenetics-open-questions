"""Independent signed species evaluation by longest distance to a sink."""

from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement
from math import gcd


@cache
def attach(fresh, older):
    """Enumerate individual offset orbits of an outgoing edge."""
    pool = fresh + older
    answer = []
    if not fresh:
        return ()
    for a in range(1, max(b * j for b, j in fresh) + 1):
        singles = []
        for i, (b, j) in enumerate(pool):
            d = gcd(a, b)
            if a // d <= j and b // d <= 2:
                for offset in range(d):
                    singles.append((i, b // d, a // d, offset))
        for size in [1, 2]:
            for arcs in combinations_with_replacement(singles, size):
                degree = sum(o for _, o, _, _ in arcs)
                if degree > 2 or all(i >= len(fresh) for i, *_ in arcs):
                    continue
                new = list(pool)
                for i, _, m, _ in arcs:
                    b, j = new[i]
                    new[i] = (b, j - m)
                if any(j < 0 for _, j in new):
                    continue

                def left(entries):
                    return tuple(sorted((b, j) for b, j in entries if j))

                answer.append(
                    (a, degree, left(new[: len(fresh)]), left(new[len(fresh) :]))
                )
    return tuple(answer)


def reverse(k, g):
    @cache
    def layer(fresh, older, stage, last, repeat, remaining):
        total = Fraction()
        if stage:
            total += layer(stage, tuple(sorted(fresh + older)), (), (), 0, remaining)
        for a, d, nf, no in attach(fresh, older):
            if a == 1 and d == 2 and not (nf or no or stage or remaining):
                total += 1
            label = (a, d)
            if label < last or (d == 1 and a > remaining):
                continue
            reps = repeat + 1 if label == last else 1
            parent = (a, 3 - d)
            next_stage = tuple(sorted(stage + (parent,)))
            total += layer(
                nf, no, next_stage, label, reps, remaining - (a if d == 1 else 0)
            ) / (a * reps)
        return total

    def bottom(sinks, last, repeat, remaining):
        answer = layer(sinks, (), (), (), 0, remaining) if sinks else Fraction()
        for a in range(1, remaining + 1):
            for d in [1, 2]:
                label = (a, d)
                if label < last:
                    continue
                reps = repeat + 1 if label == last else 1
                factors = (
                    [(a, 1)]
                    if d == 2
                    else [(a * j, -g[j]) for j in range(1, min(k, remaining // a + 1))]
                )
                for charge, weight in factors:
                    answer += (
                        bottom(sinks + (label,), label, reps, remaining - charge)
                        * weight
                        / (a * reps)
                    )
        return answer

    result = bottom((), (), 0, k)
    layer.cache_clear()
    if result.denominator != 1:
        raise ArithmeticError(result)
    return int(result)


def independent(level):
    g = [0]
    for i in range(1, level + 1):
        g.append(reverse(i, g))
    return g


if __name__ == "__main__":
    print(independent(6))
