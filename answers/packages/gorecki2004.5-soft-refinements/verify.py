"""Check exact scores and witnesses against explicit leaf placements."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import inf, prod
from random import Random

from refine import Hard, Leaf, assignment, minimum, refinements, resolved_hosts, solve


def combine(forest):
    if len(forest) == 1:
        yield forest[0]
        return
    for i in range(len(forest)):
        for j in range(i):
            pair = tuple(sorted((forest[i], forest[j]), key=repr))
            yield from combine([t for k, t in enumerate(forest) if k not in (i, j)] + [pair])


def shapes(g, labels):
    if isinstance(g, str):
        labels.append(g)
        return {len(labels)-1}
    parts = g.children if isinstance(g, Hard) else g
    sub = [shapes(child, labels) for child in parts]
    out = set()
    for choice in product(*sub):
        if isinstance(g, Hard):
            out.add(tuple(sorted(choice, key=repr)))
        else:
            out.update(combine(choice))
    return out


def unfold(host, root):
    nodes, destinations = {}, defaultdict(list)

    def visit(s, path):
        entry = nodes[path] = host[s]
        if isinstance(entry, str):
            destinations[entry].append(path)
        else:
            for port, child in enumerate(entry[1:], 1):
                visit(child, path+(port,))
    visit(root, ())
    return nodes, destinations


def evaluate(g, loc, nodes, costs, rule):
    if isinstance(g, int):
        return loc[g], 0
    children = [evaluate(t, loc, nodes, costs, rule) for t in g]
    start = children[0][0]
    while any(path[:len(start)] != start for path, _ in children):
        start = start[:-1]
    exits, stay, lost, moved = Counter(), 0, 0, 0
    for path, _ in children:
        if path == start:
            stay += 1
            continue
        exits[path[len(start)]] += 1
        for j in range(len(start)+1, len(path)):
            node = nodes[path[:j]]
            if node[0] == "donor":
                lost += path[j] == 2
                moved += path[j] == 2
            else:
                lost += len(node)-2
    copies = max(exits.values(), default=0)
    for rank in range(copies):
        used = {port for port in exits if exits[port] > rank}
        if nodes[start][0] == "donor":
            moved += 2 in used
            lost += 1 not in used and rule == "2018"
        else:
            lost += len(nodes[start])-1-len(used)
    d, l, t = costs
    return start, (sum(val for _, val in children) + d*(stay+copies-1) + l*lost + t*moved)


def decode(plan, start, loc, events):
    if isinstance(plan, Leaf):
        assert plan.position not in loc
        loc[plan.position] = start
        return plan.position
    if plan[0] == "pass":
        return decode(plan[2], start+(plan[1],), loc, events)
    parts = tuple(sorted((decode(t, start+((p,) if p else ()), loc, events)
                          for p, t in plan), key=repr))
    events[parts] = start
    return parts


def compare(g, graph, costs=(1, 1, 1), rule="2018"):
    labels = []
    trees = shapes(g, labels)
    val, host, witness = solve(g, graph, "root", costs, loss_rule=rule)
    best = inf
    for s in resolved_hosts(graph):
        nodes, destinations = unfold(s, "root")
        for loc in product(*(destinations[x] for x in labels)):
            for t in trees:
                best = min(best, evaluate(t, loc, nodes, costs, rule)[1])
    assert best == val
    if witness is None:
        assert val == inf
        return
    nodes, destinations = unfold(host, "root")
    root, plan = witness
    start, s, loc, events = (), "root", {}, {}
    while s != root:
        p = next(i for i, child in enumerate(host[s][1:], 1) if reaches(host, child, root))
        start, s = start+(p,), host[s][p]
    t = decode(plan, start, loc, events)
    assert t in trees and sorted(loc) == list(range(len(labels)))
    assert all(loc[i] in destinations[x] for i, x in enumerate(labels))
    assert all(evaluate(z, loc, nodes, costs, rule)[0] == path for z, path in events.items())
    assert evaluate(t, loc, nodes, costs, rule) == (start, val)


def reaches(host, s, root):
    return s == root or (not isinstance(host[s], str) and
                         any(reaches(host, p, root) for p in host[s][1:]))


def assignments():
    rng = Random(813)
    for k, d in product(range(2, 6), range(4)):
        for _ in range(20):
            rows = [[rng.choice([inf, -3, 0, 1, Fraction(2, 3)]) for _ in range(d+1)]
                    for _ in range(k)]
            slope = rng.randrange(4)
            seen = []
            for m in range(k):
                indexes = [0]*k + [p for p in range(1, d+1) for _ in range(m)]
                score, _ = assignment([[line[p] for p in indexes] for line in rows])
                brute = min(sum(line[p] for line, p in zip(rows, r))
                            for r in product(range(d+1), repeat=k)
                            if all(r.count(p) <= m for p in range(1, d+1)))
                assert score == brute
                seen.append(brute+slope*m-2)
            assert all(2*y <= x+z for x, y, z in zip(seen, seen[1:], seen[2:]))
            assert minimum(rows, slope, -2)[0] == min(seen)


def main():
    for d in range(2, 6):
        assert len(set(refinements((1 << d)-1))) == prod(range(1, 2*d-2, 2))
    assignments()
    graph = {s: s for s in "abcd"}
    graph.update(root=("speciation", "donor", "b", "c", "d"), donor=("donor", "a", "b"))
    genes = [("a", ("b", "c", "d"), ("a", "b")), *combinations_with_replacement("abcd", 4)]
    for g in genes:
        compare(g, graph)
    for root in ("hard", "speciation"):
        h = dict(a="a", b="b", c="c", d="d", root=(root, "donor", "b", "c", "d"),
                 donor=("donor", "a", "b"))
        for rule in ("2004", "2018"):
            for g in [Hard(("a", "b", "c", "d", "b")), Hard(("a", ("a", "b"), "b")),
                      (Hard(("a", "a", "b")), "b", "d"), "a", "missing", ("b", "b")]:
                compare(g, h, (Fraction(1, 3), 2, 0), rule)
    graph = dict(a="a", b="b", c="c", root=("speciation", "d", "r"),
                 d=("donor", "a", "r"), r=("hard", "b", "c"))
    compare(Hard(("a", "b", "c")), graph)
    graph = dict(a="a", b="b", c="c", root=("hard", "a", "b", "c"))
    assert solve(Hard(("a", "b", "c")), graph, "root")[0] == 0
    assert solve(("a", "b", "c"), graph, "root")[0] == 4
    graph = dict(a="a", b="b", c="c", root=("speciation", "a", "b", "c"))
    left, right = ("a", ("b", "c")), ("b", ("a", "c"))
    assert all(solve(x, graph, "root")[0] == 0 for x in (left, right))
    assert solve((left, right), graph, "root")[0] > 1
    compare((left, right), graph)
    graph = {s: s for s in "abcdef"}
    graph.update(root=("speciation", "bc", "rest"), bc=("speciation", "b", "c"),
                 rest=("speciation", "d1", "de"), d1=("donor", "af", "de"),
                 af=("speciation", "d2", "f"), d2=("donor", "a", "bc"),
                 de=("speciation", "d", "e"))
    g = "a"
    for species in "bcdef":
        g = g, species
    for rule, expected in (("2018", 13), ("2004", 12)):
        assert solve(g, graph, "root", loss_rule=rule)[0] == expected
        compare(g, graph, rule=rule)
        graph["de"] = ("speciation", "d", "e", "g")
        graph["g"] = "g"
        compare((g, Hard(("e", "g", "d", "g"))), graph, rule=rule)
        graph["de"] = ("speciation", "d", "e")
        graph.pop("g")
    print("Assignments, explicit scenarios and traceback agree.")


if __name__ == "__main__":
    main()
