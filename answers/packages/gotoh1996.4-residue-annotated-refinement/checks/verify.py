"""Compare the range-sweep traceback and score against uncompressed enumeration."""

from fractions import Fraction
from functools import cache
from itertools import combinations, product
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from refinement import PairTerms, merge, pair_score, realign, refine, wsp


@cache
def paths(n, m):
    if n == m == 0:
        return ("",)
    choices = ()
    if n:
        choices += tuple("P" + path for path in paths(n - 1, m))
    if m:
        choices += tuple("Q" + path for path in paths(n, m - 1))
    if n and m:
        choices += tuple("D" + path for path in paths(n - 1, m - 1))
    return choices


def projected_score(first, second, terms):
    """Independent enumeration by projected runs, with residue coordinates."""
    projected = [(a, b) for a, b in zip(first, second, strict=True) if (a, b) != ("-", "-")]
    events = [
        "M" if a != "-" and b != "-" else ("P" if b == "-" else "Q")
        for a, b in projected
    ]
    result = 0
    for i, event in enumerate(events):
        consumed = projected[:i + 1]
        p = sum(a != "-" for a, _ in consumed)
        q = sum(b != "-" for _, b in consumed)
        if event == "M":
            result += terms.match(p, q)
        else:
            gap = terms.profile_only if event == "P" else terms.query_only
            opening, extension = gap(p, q)
            result -= extension
            if i == 0 or events[i - 1] != event:
                result -= opening
    return terms.weight * result


def merge_score(profile, query, path, terms):
    aligned = merge(profile, query, path)
    assert tuple(row.replace("-", "") for row in aligned) == (
        *(row.replace("-", "") for row in profile), query
    )
    return sum(projected_score(row, aligned[-1], pair) for row, pair in zip(aligned[:-1], terms))


def random_terms(rng, n, m, fractional):
    def number(bounds):
        value = rng.randint(*bounds)
        return Fraction(value, rng.randint(1, 4)) if fractional else value

    def panel(bounds):
        return {(i, j): number(bounds) for i in range(n + 1) for j in range(m + 1)}

    matches = panel((-7, 9))
    open_p, extend_p = panel((0, 7)), panel((0, 5))
    open_q, extend_q = panel((0, 7)), panel((0, 5))
    return PairTerms(
        lambda i, j: matches[i, j],
        lambda i, j: (open_p[i, j], extend_p[i, j]),
        lambda i, j: (open_q[i, j], extend_q[i, j]),
        number((0, 4)),
    )


def check_realignments():
    rng = random.Random(6196)
    count = comparisons = 0
    for row_count, max_width, max_query in ((1, 4, 4), (2, 4, 4), (3, 3, 3)):
        masks = range(1, 1 << row_count)
        for width in range(max_width + 1):
            for occupancy in product(masks, repeat=width):
                profile = tuple(
                    "".join("A" if mask & (1 << row) else "-" for mask in occupancy)
                    for row in range(row_count)
                )
                for query_length in range(max_query + 1):
                    query = "A" * query_length
                    terms = tuple(random_terms(rng, row.count("A"), query_length, count % 13 == 0)
                                  for row in profile)
                    alternatives = paths(width, query_length)
                    expected = max(merge_score(profile, query, path, terms) for path in alternatives)
                    score, path = realign(profile, query, terms)
                    assert score == expected
                    assert path in alternatives
                    assert merge_score(profile, query, path, terms) == expected
                    count += 1
                    comparisons += len(alternatives)
    assert realign((), "AA", ()) == (0, "QQ")
    return count, comparisons


def check_refinement():
    rng = random.Random(3159)
    for _ in range(128):
        rows = ("A-BC", "-DE-", "FG--", "--HI")
        chosen = sorted(rng.sample(range(len(rows)), rng.randint(2, len(rows))))
        kept = [i for i in range(4) if any(rows[row][i] != "-" for row in chosen)]
        initial = tuple("".join(rows[row][i] for i in kept) for row in chosen)
        terms = {
            (i, j): random_terms(rng, len(first.replace("-", "")), len(second.replace("-", "")), False)
            for (i, first), (j, second) in combinations(enumerate(initial), 2)
        }
        improved = refine(initial, terms)
        assert tuple(row.replace("-", "") for row in initial) == tuple(row.replace("-", "") for row in improved)
        assert wsp(improved, terms) >= wsp(initial, terms)
        assert refine(improved, terms) == improved
        for removed, query in enumerate(improved):
            with_profiles = [row for i, row in enumerate(improved) if i != removed]
            kept = [i for i in range(len(query)) if any(row[i] != "-" for row in with_profiles)]
            profile = tuple("".join(row[i] for i in kept) for row in with_profiles)
            ungapped = query.replace("-", "")
            for path in paths(len(kept), len(ungapped)):
                alt = merge(profile, ungapped, path)
                ordered = alt[:removed] + (alt[-1],) + alt[removed:-1]
                assert wsp(ordered, terms) <= wsp(improved, terms)


def check_worked_example():
    base = PairTerms(lambda p, q: 3 if p == 1 else -2, lambda p, q: (1, 1), lambda p, q: (1, 1))
    annotated = PairTerms(
        lambda p, q: 3 if p == 1 else 0 + 2,
        lambda p, q: (1 if p == 1 else 4, 1),
        lambda p, q: (1, 1),
    )
    assert realign(("AB",), "A", (base,)) == (1, "DP")
    assert realign(("AB",), "A", (annotated,)) == (0, "PD")
    assert pair_score("A-A", "---", base) == -3


if __name__ == "__main__":
    cases, paths_scored = check_realignments()
    check_refinement()
    check_worked_example()
    print(
        f"Checked {cases} singleton problems against {paths_scored} exhaustive paths, "
        "128 complete refinements, and the worked example."
    )
