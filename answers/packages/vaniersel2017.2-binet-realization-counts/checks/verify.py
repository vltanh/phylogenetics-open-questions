"""Compare direct network enumeration, actual pair restrictions and both counters."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
import json
from math import comb
from pathlib import Path
import random
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import solver as s


def partitions(xs):
    for r in range(1, len(xs)+1):
        for left in combinations(sorted(xs), r):
            yield frozenset(left), xs.difference(left)


@cache
def forests(xs):
    if not xs:
        return ((),)
    return tuple((a,) + tail for l, r in partitions(xs) for a in networks(l)
                 for tail in forests(r))


@cache
def networks(xs):
    if len(xs) == 1:
        return (("L", min(xs)),)
    result = []
    for left, right in partitions(xs):
        if not right:
            continue
        if min(xs) in left:
            result.extend(("T", a, b) for a in networks(left) for b in networks(right))
        for first, second in partitions(left):
            if min(left) in first:
                result.extend(("R", a, b, c) for a in forests(first)
                              for b in forests(second) for c in networks(right))
    assert len(set(result)) == len(result)
    return tuple(result)


def graph_profile(net, n):
    """Restrict the literal DAG below the lowest stable ancestor of each pair."""
    dag = s.as_dag(net, list(range(n)))
    root = dag["root"]
    arcs = set(dag["arcs"])
    ids = range(dag["vertices"])
    leaves = {x: int(k) for k, x in dag["leaf_labels"].items()}
    assert len(arcs) == len(dag["arcs"]) and set(leaves) == set(range(n))
    parents = {x: {a for a, b in arcs if b == x} for x in ids}
    children = {x: {b for a, b in arcs if a == x} for x in ids}
    if n == 1:
        assert root == leaves[0] and not arcs
        return frozenset(), 0
    for v in ids:
        degree = (len(parents[v]), len(children[v]))
        if v == root:
            assert degree == (0, 2)
        elif v in leaves.values():
            assert degree == (1, 0)
        else:
            assert degree in {(1, 2), (2, 1)}
    anc, dom = {}, {}
    pending = set(ids)
    while pending:
        ready = {v for v in pending if not parents[v] & pending}
        assert ready
        for v in ready:
            anc[v] = {v}.union(*(anc[p] for p in parents[v]))
            dom[v] = {v} if not parents[v] else {v} | set.intersection(*(dom[p] for p in parents[v]))
        pending -= ready
    edges = set()
    for x, y in combinations(range(n), 2):
        i, j = leaves[x], leaves[y]
        top = max(dom[i] & dom[j], key=lambda v: len(dom[v]))
        exposed = {v for v in anc[i] | anc[j] if top in anc[v]}
        restricted = {(a, b) for a, b in arcs if a in exposed and b in exposed}
        while True:
            for v in exposed - {top, i, j}:
                p = {a for a, b in restricted if b == v}
                q = {b for a, b in restricted if a == v}
                if len(p) == len(q) == 1:
                    exposed.remove(v)
                    restricted = {(a, b) for a, b in restricted if v not in (a, b)}
                    restricted.add((p.pop(), q.pop()))
                    break
            else:
                break
        if len(exposed) == 3:
            assert restricted == {(top, i), (top, j)}
        else:
            assert len(exposed) == 5
            hybrids = [v for v in exposed if sum(b == v for a, b in restricted) == 2]
            h, = hybrids
            assert ((h, i) in restricted) != ((h, j) in restricted)
            edges.add((x, y) if (h, j) in restricted else (y, x))
    return frozenset(edges), sum(len(p) == 2 for p in parents.values())


def interval(children):
    table = {(i, i): s.counts(c)[0] for i, c in enumerate(children)}
    for j in range(1, len(children)):
        for i in range(j-1, -1, -1):
            table[i, j] = s.counts(children[i])[1]*table[i+1, j] + sum(
                table[i, k]*table[k+1, j] for k in range(i+1, j))
    return table[0, len(children)-1]


def edges_of(ticket, n):
    edges = set()
    for j in range(1, n):
        for i in range(j):
            ticket, t = divmod(ticket, 3)
            if t:
                edges.add((i, j) if t == 1 else (j, i))
    return frozenset(edges)


class Draw(Exception):
    pass


class Replay:
    def __init__(self, path):
        self.path = iter(path)

    def randrange(self, limit):
        try:
            return next(self.path)
        except StopIteration:
            raise Draw(limit)

    def choice(self, items):
        return items[self.randrange(len(items))]


def distribution(profile, path=(), mass=Fraction(1)):
    try:
        net = s.sample(profile, Replay(path))
    except Draw as ask:
        n, = ask.args
        for j in range(n):
            yield from distribution(profile, path + (j,), mass / n)
    else:
        yield net, mass


def run(check_lean):
    if check_lean:
        actual = subprocess.check_output(["lake", "env", "lean", "-DwarningAsError=true",
                                          "../checks/Tally.lean"], cwd=ROOT/"lean", text=True)
        tallies = json.loads(actual)
    rng = random.Random(1743)
    for n in range(1, 5):
        labels = tuple(range(n))
        freq, ranks, actual_fibre = Counter(), {}, {}
        for net in networks(frozenset(labels)):
            profile, rank = graph_profile(net, n)
            assert s.relation_of(net) == profile
            actual_fibre.setdefault(profile, set()).add(net)
            freq[profile] += 1
            assert ranks.setdefault(profile, rank) == rank
        for ticket in range(3**comb(n, 2)):
            edges = edges_of(ticket, n)
            expected = freq[edges]
            if check_lean:
                assert tallies[n-1][ticket] == expected
            for order in (labels, labels[::-1], tuple(rng.sample(labels, n))):
                try:
                    p = s.recognize(order, edges)
                except s.Incompatible:
                    assert expected == 0, (order, edges)
                    continue
                assert s.counts(p)[0] == expected, (order, edges)
                if order == labels:
                    weights = Counter()
                    for item, mass in distribution(p):
                        weights[item] += mass
                    assert set(weights) == actual_fibre[edges]
                    assert set(weights.values()) == {Fraction(1, expected)}
                assert s.unique(p) == (expected == 1)
                assert s.reticulations(p) == ranks[edges]
                assert graph_profile(s.sample(p, rng), n) == (edges, ranks[edges])
    for m in (2, 3, 4, 7, 12, 24, 48):
        for _ in range(5):
            sizes = [rng.randint(1, 5) for _ in range(m)]
            levels = [i for i, size in enumerate(sizes) for _ in range(size)]
            order = list(range(len(levels)))
            edges = frozenset((i, j) for i, j in combinations(order, 2) if levels[i] < levels[j])
            rng.shuffle(order)
            p = s.recognize(tuple(order), edges)
            assert s.counts(p)[0] == interval(p.children)
            assert s.relation_of(s.sample(p, rng)) == edges
    for item in ({"taxa": ["x","x"],"binets": []}, {"taxa": ["x","y"],"binets": []},
                 {"taxa": ["x","y"],"binets": [["x","y","R"],["y","x","T"]]}):
        try:
            s.read_instance(item)
        except s.Incompatible:
            continue
        raise AssertionError(item)
    print("Direct DAG restrictions, counts, compatibility, rank, uniqueness and sampling agree.")


if __name__ == "__main__":
    run("--lean" in sys.argv)
