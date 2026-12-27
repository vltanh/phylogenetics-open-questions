"""Check the induced two-run recurrence against exhaustive subword matching."""
import argparse
from dataclasses import dataclass
from functools import cache
from itertools import combinations, product
import json
from pathlib import Path
from random import Random


@dataclass(frozen=True)
class Node:
    runs: tuple
    children: tuple = ()


def runs(positions):
    intervals = []
    for i in sorted(positions):
        if intervals and intervals[-1][1] == i:
            intervals[-1] = (intervals[-1][0], i + 1)
        else:
            intervals.append((i, i + 1))
    return tuple(intervals)


def covered(intervals):
    return frozenset(i for a, b in intervals for i in range(a, b))


@cache
def width_two_parse(n, arcs):
    """Reference parser using subset splits on the small checked cases."""
    atomic = {frozenset(arc) for arc in arcs}
    paired = set().union(*atomic)
    atomic.update(frozenset((i,)) for i in range(n) if i not in paired)

    @cache
    def parse(fragment):
        coordinates = runs(fragment)
        if not fragment or len(coordinates) > 2:
            return None
        if any(len(fragment & atom) == 1 for atom in atomic if len(atom) == 2):
            return None
        if fragment in atomic:
            return Node(coordinates)
        # Include the first position in the first piece to avoid mirror work.
        first, *rest = sorted(fragment)
        for size in range(len(rest)):
            for chosen in combinations(rest, size):
                left = frozenset((first, *chosen))
                right = fragment - left
                a, b = parse(left), parse(right)
                if a is not None and b is not None:
                    return Node(coordinates, (a, b))
        return None

    return parse(frozenset(range(n)))


def induced(first, first_arcs, second, second_arcs, witness):
    x, y = zip(*witness) if witness else ((), ())
    return (
        tuple(sorted(set(x))) == x and tuple(sorted(set(y))) == y
        and all(first[i] == second[j] for i, j in witness)
        and all((a, b) in first_arcs if (c, d) in second_arcs else (a, b) not in first_arcs
                for (a, c), (b, d) in combinations(witness, 2))
    )


def optimum(first, first_arcs, second, second_arcs):
    for k in range(min(len(first), len(second)), -1, -1):
        for a in combinations(range(len(first)), k):
            for b in combinations(range(len(second)), k):
                if induced(first, first_arcs, second, second_arcs, tuple(zip(a, b))):
                    return k
    raise AssertionError("Empty common subsequence missing")


def solve(first, first_arcs, second, second_arcs, k_first, k_second, *, band=True):
    n, m = len(first), len(second)
    if min(n, m) == 0:
        return () if n <= k_first and m <= k_second else None
    parse = width_two_parse(n, first_arcs)
    if parse is None:
        raise ValueError("First annotation has no width-two parse")

    @cache
    def cut(intervals):
        inside = covered(intervals)
        return {arc: next(i for i in arc if i in inside) for arc in second_arcs
                if sum(i in inside for i in arc) == 1}

    def cuts_at(i, low, high):
        if band:
            low, high = max(low, i - k_first), min(high, i + k_second)
        return range(low, high + 1)

    @cache
    def subdivisions(node, assigned):
        choices = {a: (child, b) for child, subtree in enumerate(node.children)
                   for a, b in subtree.runs}
        cut_problems = []
        for (start, stop), (left, right) in zip(node.runs, assigned):
            pieces, internal = [], []
            position = start
            while position < stop:
                child, endpoint = choices[position]
                assert endpoint <= stop
                pieces.append(child)
                position = endpoint
                if position < stop:
                    internal.append(cuts_at(position, left, right))
            possibilities = []
            for cuts in product(*internal):
                ends = (left,) + cuts + (right,)
                if tuple(sorted(ends)) == ends:
                    possibilities.append(tuple(zip(pieces, zip(ends, ends[1:]))))
            cut_problems.append(possibilities)
        output = []
        for parent_choices in product(*cut_problems):
            child_intervals = [[], []]
            for parent in parent_choices:
                for child, interval in parent:
                    child_intervals[child].append(interval)
            output.append(tuple(tuple(i) for i in child_intervals))
        return tuple(output)

    def keep_best(table, bits, witness):
        if bits not in table or len(witness) > len(table[bits]):
            table[bits] = witness

    @cache
    def compute(node, assigned):
        external = cut(assigned)
        if len(external) > k_second:
            return {}
        table = {}
        if not node.children:
            text, pattern = sorted(covered(node.runs)), sorted(covered(assigned))
            allowed = {i: range(a, b) for (i0, i1), (a, b) in zip(node.runs, assigned)
                       for i in range(i0, i1)}
            for k in range(min(len(text), len(pattern)) + 1):
                for indices_a in combinations(text, k):
                    for indices_b in combinations(pattern, k):
                        witness = tuple(zip(indices_a, indices_b))
                        if not all(b in allowed[a] for a, b in witness):
                            continue
                        if induced(first, first_arcs, second, second_arcs, witness):
                            mask = frozenset(e for e, i in external.items() if i in indices_b)
                            keep_best(table, mask, witness)
            return table

        for left, right in subdivisions(node, assigned):
            a, b = cut(left), cut(right)
            if len(a.keys() | b.keys()) > k_second:
                continue
            bridge = sorted(a.keys() & b.keys())
            parent_arcs = sorted(external)
            assert set(parent_arcs) == a.keys() ^ b.keys()
            children_a = compute(node.children[0], left)
            children_b = compute(node.children[1], right)
            for bits in product((False, True), repeat=len(parent_arcs)):
                parent_mask = frozenset(e for e, kept in zip(parent_arcs, bits) if kept)
                for crossing_bits in product(((False, False), (False, True), (True, False)),
                                             repeat=len(bridge)):
                    left_mask = (parent_mask & frozenset(a)) | {
                        e for e, (kept, _) in zip(bridge, crossing_bits) if kept
                    }
                    right_mask = (parent_mask & frozenset(b)) | {
                        e for e, (_, kept) in zip(bridge, crossing_bits) if kept
                    }
                    if left_mask in children_a and right_mask in children_b:
                        witness = tuple(sorted(children_a[left_mask] + children_b[right_mask]))
                        keep_best(table, parent_mask, witness)
        return table

    best = compute(parse, ((0, m),)).get(frozenset())
    if best is None or n - len(best) > k_first or m - len(best) > k_second:
        return None
    return best


@cache
def matchings(positions):
    if not positions:
        return (frozenset(),)
    first, *rest = positions
    result = list(matchings(tuple(rest)))
    for i, partner in enumerate(rest):
        others = tuple(rest[:i] + rest[i + 1:])
        result.extend(a | {(first, partner)} for a in matchings(others))
    return tuple(result)


def check(first, arcs_a, second, arcs_b, budgets):
    expected = optimum(first, arcs_a, second, arcs_b)
    for k_first, k_second in budgets:
        result = solve(first, arcs_a, second, arcs_b, k_first, k_second)
        feasible = len(first) - expected <= k_first and len(second) - expected <= k_second
        assert (result is not None) == feasible, (first, arcs_a, second, arcs_b, budgets)
        if result is not None:
            assert len(result) == expected
            assert induced(first, arcs_a, second, arcs_b, result)
    aps = solve(first, arcs_a, second, arcs_b, len(first), 0, band=False)
    assert (aps is not None) == (expected == len(second))
    if aps is not None:
        assert induced(first, arcs_a, second, arcs_b, aps)
    return len(budgets) + 1


def verify():
    n = 3
    arcs = matchings(tuple(range(n)))
    words = tuple(product("AC", repeat=n))
    exact = 0
    for a, b, first, second in product(arcs, arcs, words, words):
        exact += check(first, a, second, b, ((0, 0), (1, 1), (2, 1), (3, 3)))

    rng = Random(3142026)
    random_checks = 0
    for _ in range(480):
        n, m = rng.randrange(1, 8), rng.randrange(1, 8)
        a = rng.choice(matchings(tuple(range(n))))
        b = rng.choice(matchings(tuple(range(m))))
        if width_two_parse(n, a) is None:
            continue
        first = tuple(rng.choices("ACG", k=n))
        second = tuple(rng.choices("ACG", k=m))
        thresholds = ((0, 0), (n, m), (rng.randrange(n + 1), rng.randrange(m + 1)))
        random_checks += check(first, a, second, b, thresholds)

    # The two-run fragment (0,3) contains an endpoint whose partner is in its hole.
    # Retaining both of those pattern positions across the siblings is forbidden.
    crossing = frozenset(((0, 3), (1, 4)))
    bridge = frozenset(((0, 2), (1, 4)))
    assert width_two_parse(5, crossing) is not None
    fixtures = check(tuple("ACGAC"), crossing, tuple("ACGAC"), bridge,
                     tuple(product(range(6), repeat=2)))
    fixtures += check(tuple("AC"), frozenset(), tuple("AC"), frozenset(((0, 1),)),
                      tuple(product(range(3), repeat=2)))
    empty = frozenset()
    fixtures += check((), empty, tuple("A"), empty, ((0, 0), (0, 1)))
    fixtures += check(tuple("A"), empty, (), empty, ((0, 0), (1, 0)))
    return {"exhaustive_budget_decisions": exact, "seeded_budget_decisions": random_checks,
            "targeted_budget_decisions": fixtures}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    rendered = json.dumps(verify(), indent=2) + "\n"
    target = Path(__file__).with_name("results.json")
    if args.write:
        target.write_text(rendered)
    else:
        assert rendered == target.read_text(), "different exact verification output"
    print(rendered, end="")
