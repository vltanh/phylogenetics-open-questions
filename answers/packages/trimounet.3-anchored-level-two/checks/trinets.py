"""Finite trinet laws, nonadaptive obstruction and reduced hierarchy tests."""

from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from assembly import (GENERATORS, IncompleteMarker, _downstream, _generator,
                      build, incoming, marker_failure_bound, reconstruct, restrict, voted_oracle)
from hierarchy import assemble_hierarchy, contract_singletons
from verify import iso


def cases(n):
    for kind in (*GENERATORS, "1"):
        arcs, sinks = _generator(kind)
        for assignment in product(range(len(arcs)), repeat=n-len(sinks)):
            words = [[] for _ in arcs]
            for i, side in enumerate(assignment):
                words[side].append(str(i))
            if kind == "2d" and not (words[2] or words[3]):
                continue
            yield kind, sinks, words


def local_laws():
    for n in range(3, 6):
        for kind, sinks, words in cases(n):
            truth = build(kind, sinks, words)
            labels = tuple(v for v in truth if not truth[v])
            table = {}
            for q in combinations(labels, 3):
                marker = restrict(truth, labels, q)
                table[frozenset(q)] = marker
                retic = {v for v, p in incoming(marker).items() if len(p) == 2}
                if "v" in q:
                    assert ("core", "v") in retic
                    assert marker["core", "v"] == {"v"}
                strict = (kind != "1" and set(sinks) <= set(q) and
                          (kind != "2d" or bool(set(q).intersection(words[2] + words[3]))))
                assert (len(retic) == 2) == strict
                assert contract_singletons(marker) == marker

            def oracle(key):
                assert len(key) == 3
                return table[key]

            orders = permutations(labels) if n == 3 else (labels, labels[::-1])
            for order in orders:
                shape, tips, _, rows, calls = reconstruct(order, oracle, allow_cycle=True)
                assert shape == kind
                assert calls <= min(comb(n, 3), n * (n.bit_length() + 4))
                assert iso(truth, build(shape, tips, rows))


def terminal_pair():
    """Swap the final pair and test every panel supported on the arm and its sink."""
    for kind, (arcs, sinks) in GENERATORS.items():
        for side in range(len(arcs)):
            labels = tuple("ABCDE")
            first = [[] for _ in arcs]
            first[side] = list(labels)
            if kind == "2d" and side not in (2, 3):
                first[2] = ["fix"]
            other = [word[:] for word in first]
            other[side][-2:] = "ED"
            graphs = [build(kind, sinks, words) for words in (first, other)]
            assert not iso(*graphs)
            anchor = _downstream(kind, sinks, side)
            all_labels = [v for v in graphs[0] if not graphs[0][v]]
            for size in (3, 4):
                for query in combinations((*labels, anchor), size):
                    same = iso(*(restrict(g, all_labels, query) for g in graphs))
                    assert same == (not {"D", "E", anchor} <= set(query))


def piece(kind, labels):
    if kind == "tree":
        a, b = labels
        return {0: {a, b}, a: set(), b: set()}
    arcs, terminal = _generator(kind)
    words = [[] for _ in arcs]
    side = 2 if kind == "2d" else 0
    for x in labels[len(terminal):]:
        words[side].append(x)
        side = (side + 1) % len(arcs)
    return build(kind, labels[:len(terminal)], words)


def combine(parent, pieces):
    """Identify each leaf of the parent with the corresponding component root."""
    graph = {}
    for label, part in pieces.items():
        root, = [v for v, p in incoming(part).items() if not p]

        def address(v):
            if v == root:
                return label
            return (label, v) if part[v] else v

        for v, edges in part.items():
            graph[address(v)] = {address(w) for w in edges}
    for v, edges in parent.items():
        if not edges and v in pieces:
            continue
        graph[v] = edges.copy()
    return graph


def hierarchy_cases():
    rng = Random(172)
    for arity in (2, 3, 5):
        for kind in ((*GENERATORS, "1", "tree") if arity == 2 else (*GENERATORS, "1")):
            parent_labels = tuple(f"P{i}" for i in range(arity))
            children = {}
            groups = []
            for i, v in enumerate(parent_labels):
                child_kind = ("2a", "2d", "2c", "2b", "1")[i]
                leaves = tuple(f"l{i}.{j}" for j in range(2 + i % 2))
                children[v] = piece(child_kind, leaves)
                groups.append(leaves)
            graph = combine(piece(kind, parent_labels), children)
            # A sink representative under the first component leaves a one-leaf core.
            reps = [group[0] for group in groups]
            labels = tuple(v for v in graph if not graph[v])
            raw = restrict(graph, labels, reps[:3])
            assert len(contract_singletons(raw)) < len(raw)
            for _ in range(3):
                query_set = []

                def oracle(q):
                    assert len(q) == 3
                    query_set.append(q)
                    return restrict(graph, labels, q)

                answer, calls = assemble_hierarchy(tuple(groups), oracle)
                n = len(labels)
                assert iso(graph, answer), (kind, arity, groups)
                assert calls == len(query_set) <= 2 * n * (n.bit_length() + 4)
                groups = [tuple(reversed(g)) for g in groups]
                rng.shuffle(groups)


def contamination():
    for k in range(1, 7):
        laws = [(Fraction(3, 4), Fraction(1, 12)) if i % 2 == 0 else
                (Fraction(9, 10), Fraction(1, 10)) for i in range(k)]
        failure = [Fraction(0)]*3
        for seq in product((-1, 0, 1), repeat=k):
            chance = Fraction(1)
            for (c, b), x in zip(laws, seq, strict=True):
                chance *= b if x < 0 else c if x > 0 else 1-c-b
            # Minimize the vote margin by setting the largest votes to -1.
            sorted_votes = sorted(seq, reverse=True)
            for t in range(len(failure)):
                spoiled = sum(sorted_votes[t:])-min(t, k)
                assert (spoiled <= 0) == (sum(seq) <= 2*t)
                if spoiled <= 0:
                    failure[t] += chance
        for a in (1, Fraction(3, 2), 3, 7):
            for t, prob in enumerate(failure):
                assert prob <= marker_failure_bound(laws, a, t)
        assert marker_failure_bound(laws, 3) == Fraction(2, 3)**((k+1)//2) * Fraction(3, 5)**(k//2)
    assert marker_failure_bound([(Fraction(9, 10), Fraction(1, 10))]*20, 3, 1) == 9*Fraction(3, 5)**20


def votes():
    laws = [(Fraction(1, 2), Fraction(3, 4)), (Fraction(1), Fraction(2, 3))]
    for k in range(1, 7):
        probability = Fraction()
        for outcomes in product((None, True, False), repeat=k):
            if outcomes.count(True) > outcomes.count(False):
                continue
            weight = Fraction(1)
            for i, outcome in enumerate(outcomes):
                coverage, correct = laws[i % len(laws)]
                weight *= (1-coverage if outcome is None else
                           coverage * (correct if outcome else 1-correct))
            probability += weight
        assert probability <= (1 - 2 * Fraction(1, 2) * Fraction(1, 6)**2)**k

    for kind in GENERATORS:
        labels = tuple("abcdefgh")
        graph = piece(kind, labels)
        requests = {}

        def observations(q):
            assert q not in requests
            requests[q] = True
            truth = restrict(graph, labels, q)
            alias = {v: (v if not graph[v] else ("other", v)) for v in truth}
            renamed = {alias[v]: {alias[w] for w in edges} for v, edges in truth.items()}
            return (None, {}, truth, renamed)

        shape, sinks, _, words, calls = reconstruct(labels, voted_oracle(observations))
        assert shape == kind and iso(graph, build(shape, sinks, words))
        assert calls == len(requests)
        try:
            reconstruct(labels, voted_oracle(lambda q: (None, {}, restrict(graph, labels, q))))
        except IncompleteMarker:
            pass
        else:
            raise AssertionError("malformed covered vote omitted from denominator")


if __name__ == "__main__":
    local_laws()
    print("Small generator placements agree with the trinet laws and exact assembly.")
    terminal_pair()
    print("A terminal pair requires a downstream anchor to distinguish its order.")
    hierarchy_cases()
    print("Reduced hierarchies, binets and singleton cut arcs reconstruct correctly.")
    votes()
    contamination()
    print("Erasures, topology majorities and exact failure probabilities pass.")
