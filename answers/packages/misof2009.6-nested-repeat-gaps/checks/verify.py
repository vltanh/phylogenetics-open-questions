"""Exhaustive small-MSA checks for the nested-gap characterization."""

from fractions import Fraction
from itertools import combinations, product

from repeat_gaps import analyze, envelope


def all_alignments(rows):
    if not any(rows):
        yield ("",) * len(rows)
        return
    active = [i for i, row in enumerate(rows) if row]
    for size in range(1, len(active)+1):
        for used in combinations(active, size):
            col = tuple(row[0] if i in used else "-" for i, row in enumerate(rows))
            tails = tuple(row[1:] if i in used else row for i, row in enumerate(rows))
            for suffix in all_alignments(tails):
                yield tuple(a+b for a, b in zip(col, suffix))


def pair_score(left, right):
    """Exact match +5, mismatch -3, opening 3 plus length at rate 1."""
    score = 0
    previous = ""
    for a, b in zip(left, right):
        if a == b == "-":
            continue
        if a == "-" or b == "-":
            side = "l" if a == "-" else "r"
            score -= 1 + 3*(side != previous)
            previous = side
        else:
            score += 5 if a == b else -3
            previous = ""
    return score


def score(alignment):
    return sum(pair_score(a, b) for a, b in combinations(alignment, 2))


def bound(rows):
    return sum(5*min(len(a), len(b))-abs(len(a)-len(b))-3*(len(a) != len(b))
               for a, b in combinations(rows, 2))


def words(n):
    return ["".join(x) for x in product("AC", repeat=n)]


def check_tiny():
    checked = 0
    for lengths in ((3, 2, 1), (2, 1, 1), (2, 2, 1), (2, 0, 0)):
        for rows in product(*(words(n) for n in lengths)):
            labelled = {str(i): row for i, row in enumerate(rows)}
            actual = {alignment for alignment in all_alignments(rows)
                      if score(alignment) == bound(rows)}
            got = analyze(labelled)
            assert bool(actual) == (got["status"] == "pair_bound_attained")
            if actual:
                assert len(actual) == got["optimal_alignments"]
                listed = set()
                for rank in range(len(actual)):
                    item = analyze(labelled, rank=rank)["alignment"]
                    listed.add(tuple(item[str(i)] for i in range(len(rows))))
                assert listed == actual
            checked += 1
    return checked


def check_geometry():
    tested = 0
    lengths = [1, 3, 4]
    domains = [(a, b) for a in range(5) for b in range(a, 5)]
    for bounds in product(domains, repeat=3):
        feasible = {
            x for x in product(*(range(a, b+1) for a, b in bounds))
            if all(0 <= x[j]-x[j+1] <= lengths[j+1]-lengths[j]
                   for j in range(2))
        }
        extrema = envelope(lengths, bounds)
        if not feasible:
            assert extrema is None
        else:
            assert extrema is not None
            least, greatest = extrema
            assert tuple(least) in feasible and tuple(greatest) in feasible
            for j in range(3):
                assert {x[j] for x in feasible} == set(range(least[j], greatest[j]+1))
            reached = {tuple(least)}
            pending = [tuple(least)]
            while pending:
                x = pending.pop()
                for j in range(3):
                    y = tuple(a + (i == j) for i, a in enumerate(x))
                    if y in feasible and y not in reached:
                        reached.add(y)
                        pending.append(y)
            assert reached == feasible
        tested += 1
    return tested


def check_weighted():
    rows = {"a": "ACACAC", "b": "ACAC", "c": "ACAC", "d": "AC"}
    weights = {"2": {"0": "2", "2": "0"}, "4": {"2": "3/2"}}
    got = analyze(rows, weights)
    assert got["optimal_alignments"] == 9
    feasible = [(a, b) for b in range(3) for a in range(b, b+3)]
    masses = [Fraction(weights["2"].get(str(a), "1")) *
              Fraction(weights["4"].get(str(b), "1")) for a, b in feasible]
    normalizer = sum(masses)
    for j, group in enumerate(got["groups"]):
        g = group["gap_length"]
        for s, value in enumerate(group["start_probabilities"]):
            assert Fraction(value) == sum(w for x, w in zip(feasible, masses)
                                          if x[j] == s)/normalizer
        for c, value in enumerate(group["gap_probability_by_reference_column"]):
            assert Fraction(value) == sum(w for x, w in zip(feasible, masses)
                                          if x[j] <= c < x[j]+g)/normalizer
    assert analyze({"a": "ACGT", "b": "CGT", "c": "AC"})[
        "status"
    ] == "pair_bound_unattainable"


if __name__ == "__main__":
    check_weighted()
    print(f"Verified {check_tiny()} complete small MSA comparisons and "
          f"{check_geometry()} interval-chain cases, plus exact weighted marginals.")
