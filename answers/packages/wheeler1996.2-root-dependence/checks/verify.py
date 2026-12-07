#!/usr/bin/env python3
"""Check unique-trace fixtures, interval equivalence, and the cubic score."""

from functools import cache
from itertools import product
import json


GAP = frozenset("-")
SMALL = ("A", "ACC", "GGA")
UNIQUE = ("GAACC", "GCCCCGGA", "CGACAAA")


def ordinary_profile(word):
    return tuple(frozenset(letter) for letter in word)


@cache
def pair_alignment(left, right, substitution=1, indel=1):
    @cache
    def scan(i, j):
        if i == len(left) and j == len(right):
            return 0, 1, frozenset({()})
        options = []
        if i < len(left):
            options.append((left[i], GAP, i + 1, j, indel))
        if j < len(right):
            options.append((GAP, right[j], i, j + 1, indel))
        if i < len(left) and j < len(right):
            options.append((left[i], right[j], i + 1, j + 1, substitution))
        best = 1 + (len(left) + len(right)) * max(substitution, indel)
        count = 0
        medians = set()
        for a, b, i2, j2, nonmatch_cost in options:
            common = a & b
            value, other_count, rest = scan(i2, j2)
            value += 0 if common else nonmatch_cost
            if value < best:
                best, count = value, 0
                medians.clear()
            if value == best:
                count += other_count
                new_column = common or a | b
                if new_column == GAP:
                    medians.update(rest)
                else:
                    medians.update((new_column,) + tail for tail in rest)
        return best, count, frozenset(medians)

    return scan(0, 0)


@cache
def ordinary_edit(a, b):
    """Independent scalar edit-distance implementation on ungapped words."""
    prior = list(range(len(b) + 1))
    for i, x in enumerate(a, 1):
        current = [i]
        for j, y in enumerate(b, 1):
            current.append(min(prior[j] + 1, current[-1] + 1, prior[j - 1] + (x != y)))
        prior = current
    return prior[-1]


@cache
def expands(profile):
    return frozenset("".join(state).replace("-", "") for state in product(*profile))


def best_profile_score(x, y, z):
    ordinary_x, ordinary_y, ordinary_z = map(ordinary_profile, (x, y, z))
    d, traces, profs = pair_alignment(ordinary_y, ordinary_z)
    root_results = [pair_alignment(p, ordinary_x) for p in profs]
    return d, traces, tuple(sorted((score, count) for score, count, _ in root_results))


def three_alignment(x, y, z):
    """Independent recurrence for pair-optimal-root cost and unconstrained parsimony."""
    words = (x, y, z)
    sizes = tuple(map(len, words))

    @cache
    def scan(i, j, k):
        at = (i, j, k)
        if at == sizes:
            return (0, 0), 0
        all_scores = []
        for choice in product((0, 1), repeat=3):
            if not any(choice):
                continue
            after = tuple(p + bit for p, bit in zip(at, choice))
            if any(p > end for p, end in zip(after, sizes)):
                continue
            a, b, c = (row[p] if selected else "-" for row, p, selected in zip(words, at, choice))
            (pair, root), exact = scan(*after)
            all_scores.append(((pair + (b != c), root + (a not in (b, c))),
                               exact + len({a, b, c}) - 1))
        return min(lex for lex, _ in all_scores), min(exact for _, exact in all_scores)

    return scan(0, 0, 0)


def words_through(length):
    return tuple("".join(row) for i in range(length + 1) for row in product("AC", repeat=i))


def verify_profiles():
    tokens = tuple(map(frozenset, ("A", "C", "AC", "A-", "C-", "AC-")))
    profiles = tuple(profile for n in range(3) for profile in product(tokens, repeat=n))
    profile_pairs = 0
    for p, q in product(profiles, repeat=2):
        assert pair_alignment(p, q)[0] == min(ordinary_edit(u, v) for u, v in product(expands(p), expands(q)))
        profile_pairs += 1
    pool = words_through(2)
    intervals = 0
    for x, y in product(pool, repeat=2):
        d, _, profs = pair_alignment(ordinary_profile(x), ordinary_profile(y))
        assert d == ordinary_edit(x, y)
        result = frozenset().union(*(expands(p) for p in profs))
        brute = {
            m for m in words_through(min(len(x), len(y)) + d)
            if ordinary_edit(x, m) + ordinary_edit(m, y) == d
        }
        assert result == brute
        intervals += 1
    triples = 0
    for x, y, z in product(pool, repeat=3):
        d, _, pairs = best_profile_score(x, y, z)
        (lex_d, lex_root), exact = three_alignment(x, y, z)
        assert (lex_d, lex_root) == (d, min(score for score, _ in pairs))
        assert exact <= lex_d + lex_root
        triples += 1
    return profile_pairs, intervals, triples


def verify_gap_bound():
    above_tests = 0
    sharp_tests = 0
    for n in range(1, 6):
        for x, y in product(("".join(bits) for bits in product("AC", repeat=n)), repeat=2):
            distance, count, profiles = pair_alignment(ordinary_profile(x), ordinary_profile(y), 2, n + 1)
            assert count == 1 and distance == 2 * sum(u != v for u, v in zip(x, y))
            assert all("-" not in states for profile in profiles for states in profile)
            above_tests += 1
        phase = ("AC" * n)[:n]
        opposite = ("CA" * n)[:n]
        for g in range(1, n + 1):
            cost, count, _ = pair_alignment(ordinary_profile(phase), ordinary_profile(opposite), 2, g)
            if g < n:
                assert cost < 2 * n
            else:
                assert cost < 2 * n or count > 1
            sharp_tests += 1
    return above_tests, sharp_tests


def roots(words):
    table = {}
    for root in range(3):
        x, y, z = words[root], words[(root + 1) % 3], words[(root + 2) % 3]
        d, cherry_count, root_results = best_profile_score(x, y, z)
        root_cost = min(value for value, _ in root_results)
        lex, exact = three_alignment(x, y, z)
        assert lex == (d, root_cost)
        table[x] = {
            "cherry_cost": d, "cherry_optimal_alignments": cherry_count,
            "root_costs_and_traceback_counts": root_results,
            "downpass": d + root_cost, "exact": exact,
        }
    return table


def main():
    small = roots(SMALL)
    assert [r["downpass"] for r in small.values()] == [5, 4, 4]
    assert {r["exact"] for r in small.values()} == {4}
    assert {r["cherry_optimal_alignments"] for r in small.values()} == {1}
    _, _, profs = pair_alignment(ordinary_profile("ACC"), ordinary_profile("GGA"))
    medians = frozenset().union(*(expands(p) for p in profs))
    assert medians == {"".join(row) for row in product("AG", "CG", "AC")}
    assert ordinary_edit("A", "ACC") + ordinary_edit("A", "GGA") == 4
    unique = roots(UNIQUE)
    assert [r["downpass"] for r in unique.values()] == [9, 8, 8]
    assert {r["exact"] for r in unique.values()} == {8}
    assert {r["downpass"] for r in roots(("A", "AA", "AAA")).values()} == {2}
    assert ordinary_edit("A", "AA") != ordinary_edit("A", "AAA")
    assert {r["cherry_optimal_alignments"] for r in unique.values()} == {1}
    assert all(len(r["root_costs_and_traceback_counts"]) == 1 and
               r["root_costs_and_traceback_counts"][0][1] == 1 for r in unique.values())
    profiles, intervals, triples = verify_profiles()
    above, sharp = verify_gap_bound()
    print(json.dumps({
        "small_fixture": small,
        "unique_trace_fixture": unique,
        "profile_pair_checks": profiles,
        "interval_checks": intervals,
        "three_leaf_lexicographic_checks": triples,
        "gap_bound_checks": above,
        "sharpness_checks": sharp,
    }, indent=2))


if __name__ == "__main__":
    main()
