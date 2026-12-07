"""Check full-path and detour feasibility with exact certificates on synthetic words."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, pairwise, product
from math import factorial, lcm
from random import Random

from scipy.optimize import linprog

from verify import AlignmentGraph, TRANSITIONS, path_order


def words(n, m):
    for match in range(min(n, m) + 1):
        width = n + m - match
        positions = frozenset(range(width))
        for matching in combinations(positions, match):
            for inserting in combinations(positions.difference(matching), m - match):
                yield tuple("M" if i in matching else "I" if i in inserting else "D" for i in range(width))


def prefixes(x, y, word, alphabet):
    i = j = 0
    transitions = Counter()
    matches = Counter()
    records = [((0, 0, "start"), (0,) * (alphabet ** 2 + 8))]
    previous = None
    for move in word:
        if previous:
            transitions[previous + move] += 1
        if move == "M":
            matches[x[i], y[j]] += 1
        i += int(move != "I")
        j += int(move != "D")
        summary = tuple(matches[a, b] for a, b in product(range(alphabet), repeat=2))
        summary += tuple(transitions[move] for move in TRANSITIONS)
        records.append(((i, j, move), summary))
        previous = move
    assert (i, j) == (len(x), len(y))
    return dict(records + [((i, j, "end"), records[-1][1])])


def subtract(x, y):
    return tuple(a - b for a, b in zip(x, y, strict=True))


def exact_dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def constraints(rivals, traces, chosen, lex):
    base = traces[chosen]
    end = next(reversed(base))
    source_rows, local_rows = set(), set()
    for rival in rivals:
        alt = traces[rival]
        total = subtract(alt[end], base[end])
        if lex:
            source_rows.add((total, path_order(rival) < path_order(chosen)))
        elif any(total):
            source_rows.add((total, True))
        common = [key for key in alt if key in base]
        alt_at = {key: i for i, key in enumerate(alt)}
        base_at = {key: i for i, key in enumerate(base)}
        for a, b in pairwise(common):
            different = subtract(subtract(alt[b], alt[a]), subtract(base[b], base[a]))
            if lex:
                left = rival[alt_at[a]:alt_at[b]]
                right = chosen[base_at[a]:base_at[b]]
                local_rows.add((different, path_order(left) < path_order(right)))
            elif any(different):
                local_rows.add((different, True))
    return source_rows, local_rows


def exact_alternative(rows, dimension, bound):
    if not rows:
        return True
    columns, margins = zip(*sorted(rows))
    result = linprog([0] * dimension, A_ub=[[-v for v in col] for col in columns],
                     b_ub=[-int(margin) for margin in margins], bounds=(None, None), method="highs")

    def rationalize(items):
        return [Fraction(float(v)).limit_denominator(1_000_000) for v in items]

    if result.success:
        witness = rationalize(result.x)
        assert all(exact_dot(witness, col) >= m for col, m in zip(columns, margins, strict=True))
        return True
    assert result.status == 2, result
    dual = linprog([-int(m) for m in margins],
                   A_eq=[*zip(*columns), (1,) * len(columns)], b_eq=[0] * dimension + [1],
                   bounds=(0, None), method="highs")
    assert dual.success, dual
    weights = rationalize(dual.x)
    assert sum(weights) == 1 and all(v >= 0 for v in weights)
    coeffs = [int(v * lcm(*(c.denominator for c in weights))) for v in weights]
    assert exact_dot(coeffs, margins) > 0
    assert all(exact_dot(coeffs, column) == 0 for column in zip(*columns))
    assert sum(c > 0 for c in coeffs) <= dimension + 1
    assert max(coeffs) <= factorial(dimension) * bound ** dimension
    return False


def audit_map(observations, chosen, alphabet, rng):
    n, m = map(len, observations[0])
    dimension = alphabet ** 2 + 8
    paths = tuple(words(n, m))
    by_mode = {lex: (set(), set()) for lex in (False, True)}
    for (x, y), h in zip(observations, chosen, strict=True):
        traces = {rival: prefixes(x, y, rival, alphabet) for rival in paths}
        end = next(reversed(traces[h]))
        weight = [Fraction(rng.randrange(-8, 9), rng.randrange(1, 5)) for _ in range(dimension)]
        counts = {trace[end] for trace in traces.values()}
        expect = sorted(counts, key=lambda count: (exact_dot(weight, count), count))[:2]
        graph = AlignmentGraph(x, y, alphabet)
        assert list(graph.two_best(weight)) == expect
        for lex, (full, local) in by_mode.items():
            full_rows, local_rows = constraints(paths, traces, h, lex)
            full.update(full_rows)
            local.update(local_rows)
    feasible = []
    for full, local in by_mode.values():
        result = exact_alternative(full, dimension, max(1, n + m))
        assert result == exact_alternative(local, dimension, max(1, n + m))
        feasible.append(result)
    return tuple(feasible)


def main():
    rng = Random(1278)
    for n, m in ((0, 0), (0, 2), (1, 1), (1, 2), (2, 2)):
        observations = list(product(product(range(2), repeat=n), product(range(2), repeat=m)))
        paths = tuple(words(n, m))
        for _ in range(7):
            audit_map(observations, [rng.choice(paths) for _ in observations], 2, rng)
        weight = [(n + m + 1) ** i for i in range(12)]
        supported = [min(paths, key=lambda h: (exact_dot(weight, next(reversed(prefixes(x, y, h, 2).values()))),
                                               path_order(h))) for x, y in observations]
        assert audit_map(observations, supported, 2, rng) == (True, True)
    print("Independent full-path and local feasibility, exact certificates, and second summaries agree.")


if __name__ == "__main__":
    main()
