"""Independent small-graph search and graph restrictions for level-one consensus."""

from functools import cache
from pathlib import Path
import json
from math import comb
from itertools import combinations, permutations, product
import random

from level_one import Network, consensus, frequencies, split, submasks, taxon_bits


def partitions(labels):
    if not labels:
        yield ()
        return
    x = labels[0]
    for parts in partitions(labels[1:]):
        yield ((x,),) + parts
        for i, part in enumerate(parts):
            yield parts[:i] + ((x,) + part,) + parts[i+1:]


@cache
def pieces(labels):
    if len(labels) == 1:
        return tuple(labels)
    result = []
    for groups in partitions(labels):
        if len(groups) < 2:
            continue
        for selected in product(*(pieces(group) for group in groups)):
            if len(groups) == 2:
                result.append(("fork", selected))
                continue
            for h in range(len(groups)):
                ordinary = [i for i in range(len(groups)+1) if i != h]
                for order in permutations(ordinary):
                    if order[0] < order[-1]:
                        arms = selected + (None,)
                        result.append(("cycle", (selected[h],) + tuple(arms[i] for i in order)))
    return tuple(result)


def draw(outgroup, piece, labels):
    edges, hybrids = [], []
    index = 0

    def new():
        nonlocal index
        index += 1
        return "v"+str(index)

    def visit(key, above):
        if isinstance(key, str):
            edges.append([above, key])
            return
        kind, arms = key
        if kind == "fork":
            joint = new()
            edges.append([above, joint])
            for child in arms:
                visit(child, joint)
        else:
            ring = [new() for _ in arms]
            hybrids.append(ring[0])
            for i, branch in enumerate(arms):
                edges.append([ring[i], ring[i-1]])
                if branch is None:
                    edges.append([above, ring[i]])
                else:
                    visit(branch, ring[i])

    visit(piece, outgroup)
    return {"edges": edges, "hybrids": hybrids, "labels": {x: x for x in labels}}


def literal(raw, bits, q):
    """Prune and suppress in the original labelled graph."""
    leaves = {node: bits[label] for node, label in raw["labels"].items() if q & bits[label]}
    edges = raw["edges"]
    adj = {x: set() for edge in edges for x in edge}
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    marks = set(raw["hybrids"])

    def remove(v):
        for u in adj.pop(v):
            adj[u].remove(v)
        marks.discard(v)

    while True:
        for v in adj.keys() - leaves.keys():
            if len(adj[v]) <= 1:
                remove(v)
                break
            if len(adj[v]) == 2:
                x, y = adj[v]
                hybrid = v in marks
                parallel = x in adj[y]
                remove(v)
                if not hybrid:
                    adj[x].add(y)
                    adj[y].add(x)
                    if parallel:
                        marks.difference_update((x, y))
                break
        else:
            triangle = next(({u, v, w} for u, neighbors in adj.items()
                             for v in neighbors for w in adj[v] & neighbors), None)
            if not triangle:
                break
            around = set.union(*(adj[v] for v in triangle)) - triangle
            for v in triangle:
                remove(v)
            center = next(iter(triangle))
            adj[center] = around
            for z in around:
                adj[z].add(center)

    if marks:
        h, = marks
        hybrids = [leaves[z] for z in adj[h] if z in leaves]
        assert len(hybrids) == 1
        peers = [z for z in adj if z not in leaves and z != h and z not in adj[h]]
        opposite, = [leaves[z] for z in adj[peers[0]] if z in leaves]
        return "cycle", hybrids[0], opposite
    interior = adj.keys()-leaves.keys()
    assert len(interior) == 2
    return split(q, sum(leaves[z] for z in adj[next(iter(interior))] if z in leaves))


def projection_test(graph, bits):
    for h, o in permutations(bits.values(), 2):
        ranks = {}
        for x in bits.values():
            if x in (h, o):
                continue
            for arms in graph.cycles:
                if arms[0] & h and not arms[0] & (o | x):
                    i = next(i for i, side in enumerate(arms) if o & side)
                    j = next(j for j, side in enumerate(arms) if x & side)
                    if i != j:
                        assert x not in ranks
                        ranks[x] = j-i-1 if j > i else len(arms)-1-j
            ranks.setdefault(x, 0)
        for x, y in combinations(ranks, 2):
            v = graph.view(h | o | x | y)
            if v[0] == "cycle" and v[1] == h and v[2] != o:
                assert min((x, y), key=lambda z: (ranks[z], z)) == v[2]


def enumerate_graphs(taxa):
    bits = taxon_bits(taxa)
    quartets = [sum(c) for c in combinations(bits.values(), 4)]
    signatures = {}
    for root in taxa:
        for piece in pieces(tuple(z for z in taxa if z != root)):
            raw = draw(root, piece, taxa)
            graph = Network(raw, bits)
            assert bits[root] & graph.outgroups
            signature = tuple(graph.view(q) for q in quartets)
            if signature in signatures:
                continue
            if len(taxa) < 6 or len(signatures) % 41 == 0:
                assert tuple(literal(raw, bits, q) for q in quartets) == signature
                projection_test(graph, bits)
            splits_test(graph, bits, quartets, signature)
            signatures[signature] = raw
    return signatures


def splits_test(graph, bits, qs, signature):
    full = sum(bits.values())
    nontrivial = set()
    for side in submasks(full):
        if 2 <= side.bit_count() <= len(bits)-2:
            if all(v == split(q, q & side) for q, v in zip(qs, signature)
                   if (q & side).bit_count() == 2):
                nontrivial.add(min(side, full ^ side))
    assert nontrivial == {min(side, full ^ side) for side in graph.cuts
                          if 2 <= side.bit_count() <= len(bits)-2}


def dwork_test():
    vertices = tuple(range(3))
    arcs = [(0, 1), (1, 2), (2, 0), (0, 2)]
    paths = [(u, i+len(vertices), v) for i, (u, v) in enumerate(arcs)]
    ranks = []
    for outgoing in (True, False):
        groups = []
        for i in vertices:
            attached = [m for u, m, v in paths if (u if outgoing else v) == i]
            groups.append((i, attached))
        for reverse in (False, True):
            sequence = []
            for node, attached in groups[::-1] if reverse else groups:
                middle = attached[::-1] if reverse else attached
                sequence += [node]+middle if outgoing else middle+[node]
            ranks.append({x: i for i, x in enumerate(sequence)})
    for order in permutations(range(len(vertices)+len(arcs))):
        value = sum(rank[x] > rank[y] for rank in ranks for x, y in combinations(order, 2))
        position = {v: i for i, v in enumerate(order)}
        backward = sum(position[x] > position[y] for u, m, v in paths
                       for x, y in ((u, m), (m, v)))
        assert value == 2*comb(len(order), 2)-2*len(arcs)+2*backward


def verify():
    rng = random.Random(20261226)
    report = {}
    dwork_test()
    for n, count in [(4, 15), (5, 195), (6, 3975)]:
        taxa = list("ABCDEF"[:n])
        bits = taxon_bits(taxa)
        all_views = enumerate_graphs(taxa)
        assert len(all_views) == count, (n, len(all_views))
        report[f"distinct_profiles_{n}"] = len(all_views)
        qs = [sum(c) for c in combinations(bits.values(), 4)]
        options = list(all_views)
        if n == 5:
            example = json.loads(Path(__file__).with_name("level_example.json").read_text())
            chosen = [tuple(Network(g, bits).view(q) for q in qs) for g in example["profile"]]
            scores = {candidate: sum(x != y for v in chosen for x, y in zip(candidate, v))
                      for candidate in options}
            assert [scores[c] for c in chosen] == [11, 12, 14, 11]
            assert min(scores.values()) == consensus(example)["score"] == 10
            assert list(scores.values()).count(10) == 1
            report["example_score"] = 10
        for t in range(15):
            chosen = rng.sample(options, 4)
            if t < 2:
                chosen = [chosen[0]] * 3 + [chosen[1]]
            profile = [all_views[v] for v in chosen]
            rows, extra = [], []
            if t % 2 == 0 and t >= 2:
                for i in range(12):
                    a, b, c, d = names = rng.sample(taxa, 4)
                    q = sum(bits[z] for z in names)
                    w = rng.randrange(6)
                    if i % 2:
                        rows.append({"cycle": names, "weight": w})
                        view = "cycle", bits[a], bits[c]
                    else:
                        rows.append({"split": names, "weight": w})
                        view = split(q, bits[a] | bits[b])
                    extra.append((qs.index(q), view, w))

            def cost(candidate):
                return (sum(a != b for v in chosen for a, b in zip(candidate, v)) +
                        sum(w for j, v, w in extra if candidate[j] != v))

            instance = {"taxa": taxa, "profile": profile, "rows": rows}
            result = consensus(instance, support=True)
            returned = tuple(literal(result["network"], bits, q) for q in qs)
            scores = {v: cost(v) for v in options}
            assert result["score"] == cost(returned) == min(scores.values())
            expected = {}
            for signature, score in scores.items():
                for q, view in zip(qs, signature):
                    key = (q, view)
                    if key not in expected or expected[key] > score:
                        expected[key] = score
            assert len(result["thresholds"]) == len(expected)
            for row in result["thresholds"]:
                vote = dict(row)
                gap = vote.pop("extra_votes")
                (q, count), = frequencies({"rows": [vote]}, bits).items()
                view, = count
                assert expected.pop((q, view)) == result["score"] + gap
            assert not expected
            if t == 0:
                vote = dict(max(result["thresholds"], key=lambda r: r["extra_votes"]))
                gap = vote.pop("extra_votes")
                assert gap > 0
                vote["weight"] = gap
                tied = consensus({**instance, "rows": [vote]}, support=True)
                assert tied["score"] == result["score"] + gap
                del vote["weight"]
                assert {**vote, "extra_votes": 0} in tied["thresholds"]
                vote["weight"] = gap + 1
                forced = consensus({**instance, "rows": [vote]})
                (q, counts), = frequencies({"rows": [vote]}, bits).items()
                assert literal(forced["network"], bits, q) in counts
            if t < 2:
                assert returned == chosen[0]
        empty = consensus({"taxa": taxa, "rows": []}, support=True)
        assert empty["score"] == 0
        assert all(row["extra_votes"] == 0 for row in empty["thresholds"])
    invalid = [
        {"taxa": ["a", "b", "c", "d"], "rows": [{"cycle": list("aabc")}]},
        {"taxa": list("abcd"), "rows": [{"split": list("abcd"), "weight": True}]},
        {"taxa": list("abcd"), "rows": [{"split": list("abcd"), "weight": -1}]},
        {"taxa": list("abcd"), "rows": [{"cycle": list("abcd"), "split": list("abcd")}]},
        {"taxa": taxa, "profile": [profile[0] | {"hybrids": ["A"]}]},
        {"taxa": taxa, "profile": [profile[0] | {"edges": profile[0]["edges"]*2}]},
    ]
    adjacent = {"edges": [[a, b] for a, b in ("12", "23", "34", "41", "1A", "2B", "3C",
                "45", "56", "67", "78", "85", "6D", "7E", "8F")],
                "labels": {x: x for x in taxa}, "hybrids": ["4", "5"]}
    invalid.append({"taxa": taxa, "profile": [adjacent]})
    for instance in invalid:
        try:
            consensus(instance)
        except ValueError:
            continue
        raise AssertionError(instance)
    return report


if __name__ == "__main__":
    print(verify())
