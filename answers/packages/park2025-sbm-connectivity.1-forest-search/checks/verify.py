from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import isclose, log
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from forest_search import ConnectedForestSearch, components


def partitions(n):
    if n == 0:
        yield ()
        return
    for earlier in partitions(n - 1):
        yield earlier + ((n - 1,),)
        for i, block in enumerate(earlier):
            yield earlier[:i] + (block + (n - 1,),) + earlier[i + 1:]


def feasible_targets(n, edges, lo, hi):
    targets = set()
    for partition in partitions(n):
        if not lo <= len(partition) <= hi:
            continue
        for block in partition:
            reachable = {block[0]}
            while True:
                expanded = reachable | {
                    v for u, v in [*edges, *((v, u) for u, v in edges)]
                    if u in reachable and v in block
                }
                if expanded == reachable:
                    break
                reachable = expanded
            if set(block) != reachable:
                break
        else:
            targets.add(tuple(sorted(partition)))
    return targets


def exact_kernel(search, states):
    proposal = {}
    transition = {}
    for state in states:
        q = Counter()
        p = Counter()
        for edge in state:
            remaining = state - {edge}
            completions = search.completions(remaining)
            probability = Fraction(1, len(state) * len(completions))
            for add in completions:
                other = remaining | {add}
                q[other] += probability
                ratio = search.lifted_weight(other) / search.lifted_weight(state)
                accept = min(Fraction(1), ratio)
                p[other] += probability * accept
                p[state] += probability * (1 - accept)
        proposal[state] = q
        transition[state] = p
    return proposal, transition


def entropy(law, values):
    mean = sum(float(law[x]) * values[x] for x in law)
    return (
        sum(float(law[x]) * values[x] * log(values[x]) for x in law if values[x] > 0)
        - (mean * log(mean) if mean > 0 else 0)
    )


def check(n, edges, lo, hi):
    score = lambda partition: Fraction(2 + sum(block[0] + 1 for block in partition), len(partition) + 1)
    search = ConnectedForestSearch(n, edges, lo, hi, score, Random(18))
    states = [
        state for elems in combinations(search.ground, search.rank)
        if len(components(n, search.real_edges(state := frozenset(elems)))[1])
        + len(search.real_edges(state)) == n
    ]
    assert search.initial() in states and search.search(10) in feasible_targets(n, edges, lo, hi)
    projected = Counter(search.partition(state) for state in states)
    assert set(projected) == feasible_targets(n, edges, lo, hi)
    for partition, count in projected.items():
        assert count == search.fiber_count(partition)
    if search.rank == 0:
        assert search.transition(search.initial()) == search.initial()
        return
    q, p = exact_kernel(search, states)
    weights = {x: search.lifted_weight(x) for x in states}
    total = sum(weights.values())
    pi = {x: weights[x] / total for x in states}
    uniform = {x: Fraction(1, len(states)) for x in states}
    marginals = Counter()
    for x in states:
        marginals[search.partition(x)] += pi[x]
        assert sum(q[x].values()) == sum(p[x].values()) == 1
        assert p[x][x] > 0
        for y in states:
            assert q[x][y] == q[y][x]
            assert pi[x] * p[x][y] == pi[y] * p[y][x]
            assert pi[x] * p[x][y] >= min(weights.values()) / total * q[x][y]
    assert marginals == {b: score(b) / sum(map(score, projected)) for b in projected}
    reached = {states[0]}
    while True:
        more = reached | {y for x in reached for y, v in p[x].items() if v > 0}
        if more == reached:
            break
        reached = more
    assert reached == set(states)

    ratio = max(weights.values()) / min(weights.values())
    probes = [{x: float(i + 1) for i, x in enumerate(states)}]
    probes += [{x: float(x == target) for x in states} for target in states[:3]]
    for values in probes:
        p_values = {x: sum(float(probability) * values[y] for y, probability in p[x].items()) for x in states}
        q_values = {x: sum(float(probability) * values[y] for y, probability in q[x].items()) for x in states}
        assert entropy(pi, p_values) <= (1 - 1 / float(search.rank * ratio)) * entropy(pi, values) + 1e-12
        assert entropy(uniform, q_values) <= (1 - 1 / search.rank) * entropy(uniform, values) + 1e-12


if __name__ == "__main__":
    check(4, [(0, 1), (0, 2), (0, 3)], 2, 2)
    check(4, [(0, 1), (2, 3)], 3, 3)
    check(5, [(0, 1), (0, 2), (1, 2), (3, 4)], 2, 5)
    check(3, [(0, 1), (1, 2)], 3, 3)
    print("Feasible partitions, multiplicities, posterior masses, detailed balance and entropy probes checked")
