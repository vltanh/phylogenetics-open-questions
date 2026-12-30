"""Rational checks for the stopping law, eligible pairs and label estimates."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, permutations, product
from math import comb
from types import SimpleNamespace

from binary_depth_one import DiGraph, accepted_insertions, upper_data
from native_models import pps


@cache
def trial(births, living, peak):
    """Unconditional subprobability of each accepted height."""
    result = Counter()
    if not births:
        if len(living) >= 3:
            result[peak] = F(1)
        return result
    for i, depth in enumerate(living):
        rest = living[:i] + living[i+1:]
        outcomes = (
            (2, births - 1, tuple(sorted(rest + (depth+1, depth+1))), max(peak, depth+1)),
            (1, births, rest, peak),
        )
        for multiplier, steps, future, height in outcomes:
            prob = F(multiplier, 3*len(living))
            for value, mass in trial(steps, future, height).items():
                result[value] += prob*mass
    return result


def shape_height(tree):
    return 1 + max((shape_height(child) for child in tree), default=-1)


def height_checks(n, shape_weights=None):
    law = trial(n - 1, (0,), 0)
    accepted = sum(law.values())
    alpha = F(17, 16)
    if n >= 4:
        assert F(2, 9) <= accepted <= 1
        assert sum(alpha**h * w for h, w in law.items()) <= 1 + n**3
    if shape_weights is not None:
        observed = Counter()
        for tree, mass in shape_weights.items():
            observed[shape_height(tree)] += mass
        assert observed == {h: w/accepted for h, w in law.items()}


def literal_proposals(graph):
    """Apply the insertion and recompute depth in the resulting DAG."""
    n = len(graph.parents)
    for u, v in permutations(range(n), 2):
        if v in graph.children[u] or u in graph.reachable(v):
            continue
        if len(graph.parents[u]) != 1 or len(graph.parents[v]) != 1:
            continue
        a, b = graph.parents[u][0], graph.parents[v][0]
        if any(len(graph.parents[w]) == 2 for w in (a, b)):
            continue
        if any(len(graph.parents[w]) == 2 for w in graph.children[b] if w != v):
            continue
        x, y = n, n+1
        arcs = set(graph.arcs()) - {(a, u), (b, v)}
        arcs.update(((a, x), (x, u), (b, y), (y, v), (x, y)))
        candidate = DiGraph.from_arcs(arcs)
        depths = {}
        left = set(range(n+2))
        while left:
            ready = {w for w in left if all(p in depths for p in candidate.parents[w])}
            assert ready
            for w in ready:
                parents = candidate.parents[w]
                depths[w] = (len(parents) == 2) + max((depths[p] for p in parents), default=0)
            left -= ready
        if all(depths[w] <= 1 for w in candidate.leaves):
            yield (u, v), frozenset(arcs)


def upper_leaves(graph):
    upper = upper_data(graph, {})[0]
    return upper.intersection(graph.leaves)


def proposal_checks(tree, graph):
    transitions = dict(accepted_insertions(graph))
    assert dict(literal_proposals(graph)) == {
        key: frozenset(candidate.arcs()) for key, candidate in transitions.items()
    }
    before = upper_leaves(graph)
    n = len(tree.leaves)
    j = sum(len(p) == 2 for p in graph.parents)
    costs = {v: len(tree.reachable(v).intersection(tree.leaves))
             for v in range(len(tree.parents)) if v != tree.root}
    lost = 0
    for (_, v), candidate in transitions.items():
        after = upper_leaves(candidate)
        assert after <= before and v in costs
        assert len(before - after) <= costs[v]
        lost += len(before - after)
    if 8*(j+1) <= n and 2*len(before) >= n:
        assert len(transitions) >= (len(before)-1)*(len(before)-2*j)
        assert 16*len(transitions) >= n*n
        assert F(lost, len(transitions)) <= 40*F(sum(costs.values()), n)
    if transitions:
        valid = len(transitions)
        total = len(graph.parents)*(len(graph.parents)-1)
        reject = 1 - F(valid, total)
        for c in (0, 1, 5):
            assert sum(reject**i/total for i in range(c)) == (1-reject**c)/valid
    return transitions


def fitch(graph, leaves):
    upper, _, _, _ = upper_data(graph, {})
    states = {}
    pairs = []

    def visit(v):
        if v in leaves:
            states[v] = frozenset([leaves[v]])
            return 0, v
        children = [u for u in graph.children[v] if u in upper]
        if len(children) == 1:
            result = visit(children[0])
            states[v] = states[children[0]]
            return result
        x, y = children
        left, a = visit(x)
        right, b = visit(y)
        match = states[x] & states[y]
        states[v] = match or states[x] | states[y]
        if a is not None and b is not None:
            pairs.append((a, b))
            a = b = None
        return left+right+int(not match), a if b is None else b

    cost, _ = visit(graph.root)
    return states, cost, pairs


def alphabet_checks(graph, q, compare_native):
    alphabet = tuple(range(q))
    n = len(graph.leaves)
    m = len(upper_leaves(graph))
    mismatch, sizes, exposed = Counter(), Counter(), Counter()
    separated = 0
    for index, labels in enumerate(product(alphabet, repeat=n)):
        char = dict(zip(graph.leaves, labels, strict=True))
        states, cost, pairs = fitch(graph, char)
        assert len(pairs) == m//2
        assert len({v for pair in pairs for v in pair}) == 2*len(pairs)
        count = sum(char[a] != char[b] for a, b in pairs)
        assert count <= cost
        mismatch[count] += 1
        root = states[graph.root]
        sizes[len(root)] += 1
        separated += (0 in root) != (1 in root)
        if compare_native and index % 37 == 0:
            native = pps(SimpleNamespace(
                edges=graph.arcs(), root=graph.root,
                labels=[char.get(v) for v in range(len(graph.parents))],
            ), alphabet)
            lp, ip = native.solve(False), native.solve(True)
            assert cost <= lp+1e-8 and lp <= ip+1e-8 and ip <= cost+(n-m)+1e-8
        if n == m:
            for v, s in states.items():
                path = s
                depth = 0
                u = v
                while u != graph.root:
                    u, = graph.parents[u]
                    path = path & states[u]
                    depth += 1
                for pair in combinations(sorted(path), 2):
                    exposed[v, pair, depth] += 1
    p, k = F(q-1, q), m//2
    histogram = {i: F(mismatch[i], q**n) for i in range(k+1)}
    assert histogram == {i: comb(k, i)*p**i*(1-p)**(k-i) for i in range(k+1)}
    assert sum(w/(i+1) for i, w in histogram.items()) == (1-(1-p)**(k+1))/((k+1)*p)
    assert sizes[q]*q <= q**n
    separation = F(separated, q**n)
    assert separation == sum(F(2*i*(q-i)*w, q*(q-1)*q**n) for i, w in sizes.items())
    assert separation >= F(2*(q-1), q*q)
    for (_, _, depth), count in exposed.items():
        assert F(count, q**n) <= (1-F(2*(q-1), q*q))**depth


def estimates(from_shape):
    for n in range(4, 10):
        height_checks(n)
    leaf = ()
    cherry = (leaf, leaf)
    balanced = (cherry, cherry)
    for shape in ((leaf, balanced), (leaf, (leaf, (leaf, cherry))), (cherry, (leaf, cherry))):
        tree = from_shape(shape)
        proposals = proposal_checks(tree, tree)
        for net in proposals.values():
            proposal_checks(tree, net)
        for q in (2, 3, 4):
            alphabet_checks(tree, q, False)
            for position in (0, len(proposals)//2, len(proposals)-1):
                alphabet_checks(list(proposals.values())[position], q, True)
    sixteen = from_shape(((balanced, balanced), (balanced, balanced)))
    valid = proposal_checks(sixteen, sixteen)
    for position in (0, len(valid)//2, len(valid)-1):
        proposal_checks(sixteen, list(valid.values())[position])
    print("Checked height distributions, proposals, upper pairs and finite-alphabet bounds.")
