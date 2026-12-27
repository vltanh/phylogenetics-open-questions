"""Independent full-history Kingman oracle, exact checks, and sharing checks.

The oracle retains every merged rooted genealogy and routes each extant lineage
jointly. It never uses first-merger absorption or triple-state exchangeability.
"""
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product, permutations
from pathlib import Path
import importlib.util
import json
import random
import sys

BASE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(BASE / "src"))
from quartet_dp import Node, SharedQuartetDP


def canonical(tree):
    return str(tree)


def merge(a, b):
    return tuple(sorted((a, b), key=canonical))


def rate(k):
    return k*(k-1)//2


def path_probability(k, ell, z):
    if k == ell:
        return z**rate(k)
    # Integral over the ordered event times for ONE specified merger sequence.
    out = Q(0)
    for r in range(ell, k+1):
        denominator = 1
        for s in range(ell, k+1):
            if s != r:
                denominator *= rate(s)-rate(r)
        out += z**rate(r) / denominator
    return out


def edge_outcomes(trees, z):
    trees = tuple(sorted(trees, key=canonical))
    original_k = len(trees)
    if original_k == 0:
        return {(): Q(1)}
    outcomes = defaultdict(Q)

    def descend(current):
        k = len(current)
        outcomes[current] += path_probability(original_k, k, z)
        for i, j in combinations(range(k), 2):
            new = [t for a, t in enumerate(current) if a not in (i, j)]
            new.append(merge(current[i], current[j]))
            descend(tuple(sorted(new, key=canonical)))

    descend(trees)
    assert sum(outcomes.values()) == 1
    assert all(x >= 0 for x in outcomes.values())
    return outcomes


def leaves(tree):
    if isinstance(tree, int):
        return frozenset([tree])
    return leaves(tree[0]) | leaves(tree[1])


def quartet(tree):
    """Read a two-leaf clade from the complete rooted tree; suppress root."""
    cherries = []
    def visit(t):
        if isinstance(t, int):
            return
        s = leaves(t)
        if len(s) == 2:
            cherries.append(s)
        visit(t[0]); visit(t[1])
    visit(tree)
    a = cherries[0]
    if 0 not in a:
        a = frozenset(range(4))-a
    return min(a-frozenset([0]))-1


def normalize(state):
    return tuple(sorted(state, key=lambda z: (z[0], canonical(z[1]))))


def routing_probability(assignment, gamma, rho):
    """Actual finite Polya-urn law, independently used by full-history oracle."""
    if not assignment:
        return Q(1)
    if rho == 1:
        if len(set(assignment)) > 1:
            return Q(0)
        return gamma if assignment[0] == 0 else 1-gamma
    counts = [0, 0]
    result = Q(1)
    for i, side in enumerate(assignment):
        base = gamma if side == 0 else 1-gamma
        result *= ((1-rho)*base+rho*counts[side]) / ((1-rho)+rho*i)
        counts[side] += 1
    return result


def full_history_cf(nodes, initial):
    @lru_cache(maxsize=None)
    def recurse(state):
        v = max(p for p, t in state)
        current = tuple(t for p, t in state if p == v)
        others = tuple((p, t) for p, t in state if p != v)
        out = [Q(0)]*3
        if v == 0:
            for trees, mass in edge_outcomes(current, Q(0)).items():
                if mass:
                    assert len(trees) == 1
                    out[quartet(trees[0])] += mass
            return tuple(out)
        node = nodes[v]
        if len(node.parents) == 1:
            for trees, mass in edge_outcomes(current, node.survival[0]).items():
                new = normalize(others + tuple((node.parents[0], t) for t in trees))
                answer = recurse(new)
                for k in range(3): out[k] += mass*answer[k]
        else:
            g = node.gamma
            for assignment in product(range(2), repeat=len(current)):
                groups = [tuple(t for i, t in enumerate(current) if assignment[i] == side) for side in range(2)]
                routing = routing_probability(assignment, g, node.rho)
                distributions = [edge_outcomes(groups[a], node.survival[a]) for a in range(2)]
                for (left, pl), (right, pr) in product(distributions[0].items(), distributions[1].items()):
                    new = normalize(others + tuple((node.parents[0], t) for t in left) + tuple((node.parents[1], t) for t in right))
                    answer = recurse(new)
                    for k in range(3): out[k] += routing*pl*pr*answer[k]
        return tuple(out)
    return recurse(normalize(tuple((v, i) for i, v in enumerate(initial))))


def sample_network(rng, n):
    # Arbitrary DAGs, including overlapping cycles and multifurcations.
    nodes = [Node(())]
    for v in range(1, n):
        count = rng.choice((1, 2)) if v >= 2 else 1
        parents = tuple(sorted(rng.sample(range(v), count)))
        zs = tuple(Q(rng.randrange(5), 4) for _ in parents)
        nodes.append(Node(parents, zs, Q(rng.randrange(5), 4), Q(rng.randrange(5), 4)))
    return nodes


def main():
    rng = random.Random(20261129)
    totals = {"kingman_edge_laws": 0, "full_history_comparisons": 0,
              "canonical_comparisons": 0, "tree_formula_checks": 0}
    for k in range(1, 5):
        for z in (Q(0), Q(1, 5), Q(1, 2), Q(4, 5), Q(1)):
            distribution = edge_outcomes(tuple(range(k)), z)
            assert sum(distribution.values()) == 1
            totals["kingman_edge_laws"] += 1
    for z in (Q(0), Q(1, 5), Q(1, 2), Q(4, 5), Q(1)):
        # ((A,B),(C,D)); the two internal edge survivals multiply.
        nodes = [Node(()), Node((0,), (z,)), Node((0,), (Q(1, 2),)),
                 Node((1,), (Q(1, 3),)), Node((1,), (Q(1, 3),)),
                 Node((2,), (Q(1, 3),)), Node((2,), (Q(1, 3),))]
        got = SharedQuartetDP(nodes).cf((3, 4, 5, 6))
        assert got == (1-z/3, z/6, z/6)
        assert got == full_history_cf(nodes, (3, 4, 5, 6))
        totals["tree_formula_checks"] += 1
    # Rooted binary network with two reticulations in one blob.
    parents = [(), (0,), (0,), (1, 2), (1,), (2, 4), (3,), (4,), (5,), (6,), (6,)]
    for g0, g1, rho in product((Q(0), Q(1, 3), Q(1, 2), Q(1)), (Q(0), Q(1, 3), Q(1, 2), Q(1)), (Q(0), Q(1, 3), Q(1))):
        nodes = [Node(p, tuple(Q(2, 3) for _ in p), g0 if v == 3 else g1, rho) for v, p in enumerate(parents)]
        got = SharedQuartetDP(nodes).cf((7, 8, 9, 10))
        assert got == full_history_cf(nodes, (7, 8, 9, 10))
        totals["full_history_comparisons"] += 1
    # Two parallel parent arcs are distinct populations, including a 2-cycle.
    for g, z0, z1 in product((Q(0), Q(1, 3), Q(1)), repeat=3):
        nodes = [Node(()), Node((0,), (Q(2, 3),)),
                 Node((1, 1), (z0, z1), g),
                 Node((2,), (Q(1, 2),)), Node((2,), (Q(1, 2),)),
                 Node((0,), (Q(1, 2),)), Node((0,), (Q(1, 2),))]
        got = SharedQuartetDP(nodes).cf((3, 4, 5, 6))
        assert got == full_history_cf(nodes, (3, 4, 5, 6))
        totals["full_history_comparisons"] += 1
    for n in range(2, 9):
        for case in range(4):
            nodes = sample_network(rng, n)
            dp = SharedQuartetDP(nodes)
            labelled = SharedQuartetDP(nodes, canonical=False)
            states = list(product(range(n), repeat=4))
            selected = rng.sample(states, min(len(states), 12))
            for state in selected:
                got = dp.cf(state)
                expected = full_history_cf(nodes, state)
                assert got == expected, (nodes, state, got, expected)
                assert got == labelled.cf(state)
                assert all(p >= 0 for p in got) and sum(got) == 1
                totals["full_history_comparisons"] += 1
                totals["canonical_comparisons"] += 1
            assert labelled.states <= n**4
            assert labelled.transitions <= 4*labelled.states
    # Sharing: all 70 leaf quartets of one 8-taxon tree use one memo table.
    nodes = [Node(())]
    for v in range(1, 15):
        nodes.append(Node(((v-1)//2,), (Q(2, 3),)))
    dp = SharedQuartetDP(nodes)
    answers = dp.all_quartets()
    independent_states = 0
    for state, got in answers.items():
        separate = SharedQuartetDP(nodes)
        assert separate.cf(state) == got
        independent_states += separate.states
    assert dp.states < independent_states
    totals.update(shared_quartets=len(answers), shared_states=dp.states,
                  separate_states=independent_states, shared_transitions=dp.transitions)
    print(json.dumps(totals, indent=2))


if __name__ == "__main__":
    main()
