"""Cross-check restriction codes and revisions on labelled binary directed graphs."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from merger import Candidate, first_failure, merge
from subnetwork_repair import gall_signature, repair_gall, triple_occurrences, weighted_ambiguity
from verify import galls, observations


@dataclass(frozen=True)
class Dag:
    root: int
    leaves: frozenset
    arcs: frozenset


def gall(topology, start):
    hybrid, left, right = topology
    retic = start + 1
    next_vertex = retic + 1
    arcs = {(retic, hybrid)}
    for arm in (left, right):
        parent = start
        for label in arm:
            arcs.update({(parent, next_vertex), (next_vertex, label)})
            parent = next_vertex
            next_vertex += 1
        arcs.add((parent, retic))
    return Dag(start, frozenset((hybrid,) + left + right), frozenset(arcs))


def join(left, right):
    root = max(max(edge) for edge in left.arcs | right.arcs) + 1
    assert not left.leaves.intersection(right.leaves)
    assert not {x for arc in left.arcs for x in arc}.intersection(
        x for arc in right.arcs for x in arc)
    return Dag(root, left.leaves | right.leaves,
               left.arcs | right.arcs | {(root, left.root), (root, right.root)})


def adjacency(root, arcs):
    parents, children = {root: set()}, {root: set()}
    for u, v in arcs:
        parents.setdefault(u, set())
        parents.setdefault(v, set()).add(u)
        children.setdefault(v, set())
        children.setdefault(u, set()).add(v)
    return parents, children


def validate(g):
    parents, children = adjacency(g.root, g.arcs)
    assert {v for v in children if not children[v]} == g.leaves
    assert not parents[g.root]
    if len(g.leaves) == 1:
        assert g.root in g.leaves and not g.arcs
        return frozenset()
    retics = {v for v in parents if len(parents[v]) == 2}
    for v in parents:
        degree = len(parents[v]), len(children[v])
        assert degree == ((0, 2) if v == g.root else (1, 0) if v in g.leaves else
                          (2, 1) if v in retics else (1, 2))
    assert len(parents) + 1 == 2 * (len(g.leaves) + len(retics))
    return frozenset(retics)


@lru_cache(maxsize=20000)
def restrict(g, selected):
    assert selected and selected <= g.leaves
    _, children = adjacency(g.root, g.arcs)

    def walk(path):
        v = path[-1]
        if v in selected:
            yield path
        for child in children[v]:
            assert child not in path
            yield from walk((*path, child))

    paths = list(walk((g.root,)))
    assert {path[-1] for path in paths} == selected
    common = set.intersection(*(set(p) for p in paths))
    lsa = next(v for v in reversed(paths[0]) if v in common)
    arcs = set()
    for p in paths:
        q = p[p.index(lsa):]
        arcs.update(zip(q, q[1:]))
    while True:
        parents, children = adjacency(lsa, arcs)
        series = [v for v in parents if len(parents[v]) == len(children[v]) == 1]
        if not series:
            break
        v = min(series)
        u, = parents[v]
        w, = children[v]
        arcs.difference_update({(u, v), (v, w)})
        arcs.add((u, w))
    result = Dag(lsa, selected, frozenset(arcs))
    validate(result)
    return result


@lru_cache(maxsize=20000)
def canonical(g):
    """Order invariant vertex classes and exhaust all ties inside a class."""
    parents, children = adjacency(g.root, g.arcs)

    @lru_cache(None)
    def descendants(v):
        if v in g.leaves:
            return frozenset({v})
        return frozenset().union(*(descendants(u) for u in children[v]))

    classes = defaultdict(list)
    for v in children:
        color = (v == g.root, v if v in g.leaves else -1, len(parents[v]), len(children[v]),
                 tuple(sorted(descendants(v))))
        classes[color].append(v)

    def serialize(parts):
        order = {v: i for i, v in enumerate(x for p in parts for x in p)}
        return tuple(sorted((order[u], order[v]) for u, v in g.arcs))

    keys = tuple(sorted(classes))
    return keys, min(serialize(items) for items in product(*(permutations(classes[k]) for k in keys)))


def predicates(g, selected):
    """Evaluate marker, order and rooted triples of GallRecord."""
    hybrid, left, right = g
    before = {(x, y) for arm in (left, right) for x, y in combinations(arm, 2)}
    marker = frozenset((hybrid, x) for x in selected if hybrid in selected and x != hybrid)
    order = frozenset((hybrid, x, y) for x, y in before if {hybrid, x, y} <= selected)
    rooted = frozenset((x, y, z) for x, y, z in permutations(selected - {hybrid}, 3)
                       if ((x, y) in before or (y, x) in before)
                       and (x, z) not in before and (y, z) not in before)
    return marker, order, rooted


def subsets(taxa):
    for k in range(1, len(taxa) + 1):
        yield from map(frozenset, combinations(taxa, k))


def verify_codes(stats):
    taxa = tuple(range(5))
    by_graph, by_predicate, by_arm = {}, {}, {}
    for topology in galls(taxa):
        g = gall(topology, len(taxa))
        validate(g)
        direct = {S: restrict(g, S) for S in subsets(taxa)}
        for S, observed in direct.items():
            key = canonical(observed)
            formula = predicates(topology, S)
            arm = gall_signature(*topology, S)
            assert by_graph.setdefault(key, (S, formula, arm)) == (S, formula, arm)
            assert by_predicate.setdefault((S, formula), key) == key
            assert by_arm.setdefault((S, arm), key) == key
            stats["dag_codes"] += 1
            for T in subsets(S):
                assert canonical(restrict(observed, T)) == canonical(direct[T])
                stats["nested_restrictions"] += 1


def profile(key, graph, schedule):
    events = validate(graph)
    cards = tuple(restrict(graph, s) for s in schedule)
    proof = tuple((r, frozenset(i for i, card in enumerate(cards) if r in validate(card)))
                  for r in events)
    return Candidate(key, tuple(map(canonical, cards)), proof)


def verify_decoder(stats):
    taxa = tuple(range(4))
    all_galls = list(galls(taxa))
    schedule = tuple(frozenset(t) for t in combinations(taxa, 3) for _ in range(3))
    weights = (9, 2, 2) * 4
    for known, allowed in ((None, taxa), (1, {1}), (None, {0, 2})):
        possible = [g for g in all_galls if g[0] in allowed]
        candidates = [profile(i, gall(g, 4), schedule) for i, g in enumerate(possible)]
        threshold = first_failure(candidates, weights)
        radius, _ = weighted_ambiguity(triple_occurrences(taxa, schedule, known, allowed), weights)
        assert radius == threshold.cost == 9
        for i, real in enumerate(possible):
            source = observations(real, schedule)
            other = (i + 1) % len(possible)
            false = observations(possible[other], schedule)
            attack = {1, 2, 4, 5}
            damaged = tuple(false[j] if j in attack else x for j, x in enumerate(source))
            _, repaired = repair_gall(iter(taxa), (iter(t) for t in schedule),
                                      iter(damaged), iter(weights), known, iter(allowed))
            assert repaired == source
            seen = tuple(candidates[other].records[j] if j in attack else x
                         for j, x in enumerate(candidates[i].records))
            winner, = merge(candidates, seen, weights)
            assert winner.repaired == candidates[i].records and winner.candidate.key == i
            invalid = [v if j not in attack else ("unclassified",)
                       for j, v in enumerate(source)]
            assert repair_gall(taxa, schedule, invalid, weights, known, allowed)[1] == source
            stats["voting_and_global"] += 1


def verify_joint_dags(stats):
    # All right-hand event evidence comes from the final position.
    left = gall((0, (1, 2), ()), 6)
    right = gall((3, (4,), (5,)), 10)
    g = join(left, right)
    schedule = tuple(map(frozenset, ((0, 1, 2), (0, 1, 2, 4), (0, 2, 4, 5), (0, 1, 3, 4))))
    truth = profile("nested", g, schedule)
    witness = first_failure([truth])
    assert witness.cost == 1 and witness.changed == {3}
    false = join(left, gall((4, (3,), (5,)), 10))
    replacement = profile("replacement", false, schedule)
    seen = witness.profile(lambda i, _: replacement.records[i])
    assert not merge([truth], seen)
    assert not merge([truth], (*truth.records[:3], None))
    good, = merge([truth], truth.records)
    assert good.repaired == truth.records
    stats["joint_event_checks"] += 1


if __name__ == "__main__":
    stats = Counter()
    verify_codes(stats)
    verify_decoder(stats)
    verify_joint_dags(stats)
    print(json.dumps(dict(stats), sort_keys=True, indent=2))
