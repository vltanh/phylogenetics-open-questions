"""Check natural-gap separators using run scores after explicit projection."""
from functools import cache
from itertools import combinations, product
from math import inf


def pairs(n):
    return tuple(combinations(range(n), 2))


def project(columns, pair):
    i, j = pair
    return tuple((a[i], a[j]) for a in columns if a[i] or a[j])


def score(columns, charges, incoming=None):
    result = 0
    for pair, opens in charges.items():
        states = tuple(0 if x and y else 1 if x else 2 for x, y in project(columns, pair))
        prev = 0 if incoming is None else incoming[pair]
        for state in states:
            if state:
                result += 1
                if state != prev:
                    result += opens[state - 1]
            prev = state
    return result


def reset(anchor, charges):
    history = {}
    for pair in charges:
        visible = project(anchor, pair)
        if not visible:
            history[pair] = 0
        else:
            x, y = visible[-1]
            history[pair] = 0 if x and y else 1 if x else 2
    return history


def independent(columns, anchor, right, charges):
    return score(columns + anchor, charges) + score(right, charges, reset(anchor, charges))


def witness(anchor, missing_pair, charges, n):
    i, j = missing_pair
    if charges[missing_pair][0] == 0:
        i, j = j, i
    zero = (False,) * n
    x = tuple(k == i for k in range(n))
    y = tuple(k == j for k in range(n))
    both = tuple(k in missing_pair for k in range(n))
    left, right = ((both, zero), (y, x)), ((both, zero), (x, y))
    totals = [score(l + anchor + r, charges) for l, r in product(left, right)]
    return totals[3] - totals[2] - totals[1] + totals[0]


def check_boundaries():
    separability_comparisons = failure_witnesses = 0
    for count in (2, 3):
        alphabet = tuple(product((False, True), repeat=count))
        flanks = tuple(product(alphabet, repeat=2))
        for weighted in (False, True):
            charges = {p: (2, 3) for p in pairs(count)}
            if weighted:
                charges[0, 1] = (0, 0)
                if count == 3:
                    charges[0, 2] = (0, 5)
            for width in (0, 1, 2):
                for anchor in product(alphabet, repeat=width):
                    missing = [p for p, g in charges.items() if any(g) and not project(anchor, p)]
                    if missing:
                        pair = missing[0]
                        assert witness(anchor, pair, charges, count) == -next(g for g in charges[pair] if g)
                        failure_witnesses += 1
                    else:
                        for left, right in product(flanks, repeat=2):
                            assert score(left + anchor + right, charges) == independent(left, anchor, right, charges)
                            separability_comparisons += 1
    return separability_comparisons, failure_witnesses


@cache
def compact_alignments(remaining):
    if not any(remaining):
        return ((),)
    possibilities = []
    for step in product((False, True), repeat=len(remaining)):
        if not any(step) or any(take > left for take, left in zip(step, remaining)):
            continue
        after = tuple(left - take for take, left in zip(step, remaining))
        possibilities.extend((step, *tail) for tail in compact_alignments(after))
    return tuple(possibilities)


def check_budgets():
    charges = {(0, 1): (2, 3), (0, 2): (2, 3), (1, 2): (2, 3)}
    # Row 0 is entirely absent from the first anchor. Each of the other rows
    # has a residue in a different column, so every pair is covered.
    a = ((False, True, False), (False, False, True))
    b = ((True, False, False), (False, True, True))
    alternatives = [compact_alignments(r) for r in ((1, 1, 1), (2, 1, 0), (1, 2, 1))]
    blocks = (a, b, ())
    starts = ({p: 0 for p in charges}, reset(a, charges), reset(b, charges))
    choice_tables = [
        {d: min(score(x + anchor, charges, incoming) for x in opts if len(x) == d)
         for d in {len(x) for x in opts}}
        for opts, anchor, incoming in zip(alternatives, blocks, starts)
    ]
    full = [(sum(map(len, (u, v, w))), score(u + a + v + b + w, charges))
            for u, v, w in product(*alternatives)]
    cap_count = 0
    for cap in range(13):
        dp = [0] * (cap + 1)
        for table in choice_tables:
            dp = [
                min((dp[b - d] + value for d, value in table.items() if d <= b), default=inf)
                for b in range(cap + 1)
            ]
        assert dp[cap] == min((cost for width, cost in full if width <= cap), default=inf)
        cap_count += 1
    return cap_count, len(full)


if __name__ == "__main__":
    import json

    comparisons, witnesses = check_boundaries()
    caps, full = check_budgets()
    print(json.dumps({
        "separable_score_comparisons": comparisons,
        "nonseparating_anchors_with_witnesses": witnesses,
        "width_caps": caps,
        "full_anchored_alignments": full,
    }, indent=2))
