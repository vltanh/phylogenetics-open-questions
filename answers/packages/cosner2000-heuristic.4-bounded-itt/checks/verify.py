#!/usr/bin/env python3
from itertools import permutations, product
from pathlib import Path
from fractions import Fraction
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from score import bounded_score, circle, direct_score, expand, flip, reduced_endpoints


def all_words(n):
    for order in permutations(range(1, n + 1)):
        for signs in product((-1, 1), repeat=n):
            yield tuple(x * s for x, s in zip(order, signs))


def circular_neighbors_oracle(word, costs):
    # Independent convention: choose the three cut positions and move either
    # neighboring arc around the third. A reversal uses two cut positions.
    from itertools import combinations
    n = len(word)
    for a, b in combinations(range(n), 2):
        x, y = word[a:b], word[b:] + word[:a]
        if len(x) >= 2:
            yield circle(flip(x) + y), costs[0]
        if len(y) >= 2:
            yield circle(x + flip(y)), costs[0]
    for a, b, c in combinations(range(n), 3):
        arcs = word[a:b], word[b:c], word[c:] + word[:a]
        for i, moved in enumerate(arcs):
            if len(moved) >= 2:
                following, last = arcs[(i + 1) % 3], arcs[(i + 2) % 3]
                yield circle(moved + last + following), costs[1]
                yield circle(flip(moved) + last + following), costs[2]


def oracle_scores(start, costs, budget):
    frontier = {circle(start): 0}
    for _ in range(budget // min(costs)):
        following = dict(frontier)
        for word, score in frontier.items():
            for neighbor, step in circular_neighbors_oracle(word, costs):
                if score + step <= budget:
                    following[neighbor] = min(following.get(neighbor, budget + 1), score + step)
        frontier = following
    return frontier


def main():
    rng = random.Random(2718)
    comparisons = 0
    for circular in (False, True):
        all_states = list(all_words(4))
        if circular:
            all_states = sorted({circle(word) for word in all_states})
        for costs, budget in [((1, 3, 2), 4), ((3, 2, 1), 3), ((10, 21, 21), 31)]:
            origin = (1, 2, 3, 4)
            oracle = oracle_scores(origin, costs, budget) if circular else None
            selected = all_states if circular else rng.sample(all_states, 28)
            for target in selected:
                expected = oracle.get(target) if circular else direct_score(origin, target, budget, costs, False)
                assert bounded_score(origin, target, budget, costs, circular) == expected, (origin, target, costs)
                comparisons += 1
    costs = (10, 21, 21)
    # A test in which a one-marker flip is illegal, even though all other
    # markers are conjoined in one much longer common strip.
    origin = tuple(range(1, 2001))
    target = (-1,) + origin[1:]
    # On a circle, flipping the complementary strip is a valid reversal.
    assert bounded_score(origin, target, 10, costs) == 10
    assert bounded_score(origin, target, 10, costs, False) is None
    assert max(len(s) for s, _ in reduced_endpoints(origin, target, 3, True)) <= 9

    # Single edits on a larger input check actual shortened search; the
    # strict independent oracle is used above.
    cases = 0
    for edit, expected, costs in [
        ((1, -2, 3, 4), 10, (10, 21, 21)),
        ((1, 3, 2, 4), 21, (10, 21, 21)),
        ((1, 3, -2, 4), 20, (10, 21, 21)),
        ((1, 3, -2, 4), 15, (10, 21, 15)),
    ]:
        blocks = [tuple(range(20 * i + 1, 20 * i + 21)) for i in range(4)]
        source, target = expand((1, 2, 3, 4), blocks), expand(edit, blocks)
        assert bounded_score(source, target, expected, costs) == expected
        assert bounded_score(source, target, expected - 1, costs) is None
        guard = max(len(s) for s, _ in reduced_endpoints(source, target, 3 * (expected // 10), True))
        assert guard < len(source)
        cases += 1
    # A coherent long strip supplies a buffer in all 48 four-strip target
    # classes. Compare the claimed constructive bound with a cut oracle.
    blocks = [(1, 2), (3,), (4,), (5,)]
    source = expand((1, 2, 3, 4), blocks)
    oracle_costs = (2, 3, 1)
    scores = oracle_scores(source, oracle_costs, 4 * (2 * oracle_costs[0] + 3 * oracle_costs[1]))
    targets = {circle(expand(word, blocks)) for word in all_words(4)}
    assert targets <= scores.keys()
    assert bounded_score((1, 2, 3), (1, -2, 3), Fraction(1, 2),
                         (Fraction(1, 2), 2, 2)) == Fraction(1, 2)
    print(f"{comparisons} small exact comparisons, {cases + 1} shortened cases, "
          f"and {len(targets)} circular reachability checks passed")


if __name__ == "__main__":
    main()
