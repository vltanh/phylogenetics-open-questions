#!/usr/bin/env python3
"""Check literal source arithmetic, slot interpolation and bounded search."""
from fractions import Fraction
from itertools import product, repeat
from math import comb, prod
import json
from pathlib import Path
import random

from solver import (sweep, block_best, search, source_merge, exact_equal_total_maximum, interpolate_sparse,
                    interpolate_alignment, parse_row, render_row)


def compositions(total, count, positive=True):
    if count == 0:
        if total == 0:
            yield []
        return
    if count == 1:
        if total >= int(positive):
            yield [total]
        return
    low = int(positive)
    for first in range(low, total - low * (count - 1) + 1):
        for tail in compositions(total - first, count - 1, positive):
            yield [first] + tail


def literal_source(runs, target, u, v):
    # Imperative replay of Algorithms 9 and 10, independent of solver's formula.
    data = list(runs)
    q = -((-len(data) * u.numerator) // u.denominator)
    if q > 1:
        for _ in range(1, q):
            data[0] += data[1]
            del data[1]
    difference = target - data[0]
    step = ((abs(difference) + 1) * v.numerator) // v.denominator
    if difference > 0:
        data[0] += step
    elif difference < 0:
        data[0] -= step
    return data


def prefix_round(a, b, p, d):
    # Independent cumulative-floor definition, including every zero slot.
    sa = sb = previous = 0
    result = []
    for x, y in zip(a, b):
        sa += x
        sb += y
        current = ((d - p) * sa + p * sb) // d
        result.append(current - previous)
        previous = current
    return result


def sparse(v):
    return [(i, x) for i, x in enumerate(v) if x]


def dense(v, n):
    out = [0] * n
    for i, x in v:
        out[i] = x
    return out


def run():
    counts = {"source_cases": 0, "sharp_maxima": 0, "independent_draws": 0,
              "slot_interpolations": 0, "alignment_interpolations": 0,
              "swarm_updates": 0}
    draws = sorted({Fraction(p, d) for d in range(1, 11) for p in range(d)})
    for total in range(1, 13):
        for k in range(1, min(total, 8) + 1):
            predicted = exact_equal_total_maximum(total, k)
            maximum = 0
            for runs in compositions(total, k):
                for r in draws:
                    result = literal_source(runs, total, r, r)
                    assert source_merge(runs, total, r) == result
                    q = max(1, -((-k * r.numerator) // r.denominator))
                    s = sum(runs[:q])
                    closed = total + ((total - s + 1) * r.numerator) // r.denominator
                    assert sum(result) == closed
                    maximum = max(maximum, sum(result))
                    assert sum(result) <= predicted["maximum"]
                    counts["source_cases"] += 1
            assert maximum == predicted["maximum"]
            witness = source_merge(predicted["runs"], total,
                                   Fraction(predicted["p"], predicted["d"]))
            assert sum(witness) == maximum
            counts["sharp_maxima"] += 1
            if k > 1:
                for u, v in product(draws[::4], repeat=2):
                    witness = literal_source(predicted["runs"], total, u, v)
                    assert sum(witness) <= 2 * total - 1
                    assert witness == source_merge(predicted["runs"], total, u, v)
                    counts["independent_draws"] += 1
                assert sum(source_merge(predicted["runs"], total,
                                        Fraction(0), Fraction(total - 1, total))) == 2 * total - 1
    for n in range(5):
        values = list(product(range(3 if n < 4 else 2), repeat=n))
        for a, b in product(values, repeat=2):
            for d in range(1, 7):
                for p in range(d + 1):
                    c = prefix_round(a, b, p, d)
                    actual = dense(interpolate_sparse(sparse(a), sparse(b), p, d), n)
                    assert actual == c
                    assert sum(c) == ((d - p) * sum(a) + p * sum(b)) // d
                    assert min(sum(a), sum(b)) <= sum(c) <= max(sum(a), sum(b))
                    assert all(x >= 0 for x in c)
                    assert all(x == 0 for x, y, z in zip(c, a, b) if y == z == 0)
                    if p == 0:
                        assert c == list(a)
                    if p == d:
                        assert c == list(b)
                    if a == b:
                        assert c == list(a)
                    counts["slot_interpolations"] += 1
    rng = random.Random(1701)
    words = ["ACG", "AG", "", "GGCG"]
    population = []
    for _ in range(300):
        widths = [rng.randrange(4, 15), rng.randrange(4, 15)]
        alignments = []
        for width in widths:
            rows = []
            for word in words:
                gap_vector = [0] * (len(word) + 1)
                for __ in range(width - len(word)):
                    gap_vector[rng.randrange(len(gap_vector))] += 1
                rows.append(render_row(word, sparse(gap_vector)))
            alignments.append(rows)
        for d in range(1, 8):
            for p in range(d + 1):
                c = interpolate_alignment(*alignments, p, d)
                assert [parse_row(row)[0] for row in c] == words
                assert {len(row) for row in c} == {((d - p) * widths[0] + p * widths[1]) // d}
                counts["alignment_interpolations"] += 1
        if len(population) < 9:
            population.extend(alignments)
    cap = max(map(len, [a[0] for a in population]))
    archive = list(population)
    for _ in range(1000):
        current, personal, global_best = (rng.choice(archive) for __ in range(3))
        d1, d2, dc = (rng.randrange(1, 17) for __ in range(3))
        p1, p2, pc = rng.randrange(d1 + 1), rng.randrange(d2 + 1), rng.randrange(dc + 1)
        x = interpolate_alignment(current, personal, p1, d1)
        y = interpolate_alignment(current, global_best, p2, d2)
        z = interpolate_alignment(x, y, pc, dc)
        assert len(z[0]) <= cap
        archive.append(z)
        counts["swarm_updates"] += 1
    assert source_merge([1, 7], 8, Fraction(1, 2)) == [5, 7]
    demo = interpolate_alignment(["-A-------C", "GGGGGGGGGG"],
                                 ["--------AC", "GGGGGGGGGG"], 1, 2)
    assert demo == ["----A----C", "GGGGGGGGGG"]
    for family in [(), ("",), ("A", "A"), ("AC", "CA", ""), ("AA", "C", "A")]:
        cap = 4
        generated = list(sweep(family, cap))
        independent = set()
        for width in range(cap + 1):
            choices = [[render_row(x, sparse(g)) for g in
                        compositions(width - len(x), len(x) + 1, False)]
                       for x in family]
            independent.update((width, rows) for rows in product(*choices))
        assert len(generated) == len(independent) and set(generated) == independent
        assert len(generated) == sum(prod(comb(w, len(x)) for x in family)
                                     for w in range(cap + 1))
        if not family:
            continue
        def score(rows):
            return sum((i+1) * (j+1) for i, r in enumerate(rows)
                       for j, c in enumerate(r) if c != "-") - 2 * len(rows[0])
        start = generated[0][1]
        frozen = ((1, 2), (1, 2), (1, 2))
        trace = list(search([start], cap, score, repeat(frozen)))
        assert len(trace) == len(generated)
        assert all((len(a[0]), a) in independent for a in trace)
        assert list(map(score, trace)) == sorted(map(score, trace))
        assert score(trace[-1]) == max(score(a) for _, a in independent)
        full = generated[-1][1]
        for indices in [[], [0], list(reversed(range(len(full))))]:
            candidate = block_best(full, indices, score)
            allowed = [a for w, a in independent if w == cap and
                       all(a[i] == full[i] for i in range(len(full)) if i not in indices)]
            assert candidate in allowed and score(candidate) == max(map(score, allowed))

    trapped = ("AC-", "-AC", "AAA")
    def matches(rows):
        return sum(a == b and a != "-" for a, b in zip(*rows[:2]))
    assert tuple(interpolate_alignment(trapped, trapped, 1, 2)) == trapped
    improved = block_best(trapped, [1], matches)
    assert improved == ("AC-", "AC-", "AAA")
    archive = list(search([trapped], 3, matches, repeat(frozen)))
    assert matches(archive[-1]) == 2 > matches(trapped)
    counts["escape_example"] = dict(initial=trapped, block=improved,
                                     swarm_archive=archive[-1])
    counts["status"] = "passed"
    print(json.dumps(counts, indent=2))
    return counts


if __name__ == "__main__":
    receipt = run()
    Path(__file__).with_name("verification.json").write_text(json.dumps(receipt, indent=2) + "\n")
