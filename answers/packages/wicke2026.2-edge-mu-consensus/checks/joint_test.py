"""Independent enumeration by unordered partitions of the exit subtrees."""

from functools import cache
from itertools import count, product
import random

from verify import F, Graph, independent_mu, loss_table, objective, order_pairs, raw_distance
from joint import joint_median


def partitions(labels):
    if not labels:
        yield ()
        return
    first = (labels[0],)
    for tail in partitions(labels[1:]):
        yield (first,) + tail
        for j, block in enumerate(tail):
            yield tail[:j] + (first + block,) + tail[j+1:]


@cache
def networks(labels, multi):
    if len(labels) == 1:
        return (Graph(0, (), {0: labels[0]}),)
    pool = []
    for blocks in partitions(labels):
        if len(blocks) == 1:
            continue
        ports = tuple(range(len(blocks)))
        for exits in product(*(networks(block, multi) for block in blocks)):
            numbers = count(1)
            arcs, leaves, roots = [], {}, []
            for graph in exits:
                verts = {v: next(numbers) for v in graph.order}
                arcs.extend((verts[u], verts[v]) for u, v in graph.arcs)
                leaves.update({verts[v]: label for v, label in graph.labels.items()})
                roots.append(verts[graph.root])
            if multi or len(ports) == 2:
                pool.append(Graph(0, (*arcs, *((0, r) for r in roots)), leaves))
            hybrid = next(numbers)
            for h in ports:
                for sides in order_pairs(tuple(p for p in ports if p != h)):
                    full = arcs + [(hybrid, roots[h])]
                    for side in sides:
                        end = hybrid
                        for p in reversed(side):
                            vertex = next(numbers)
                            full.extend([(vertex, end), (vertex, roots[p])])
                            end = vertex
                        full.append((0, end))
                    pool.append(Graph(0, tuple(full), leaves))
    return tuple(pool)


def canonical(graph):
    # Sort children in the unfolding. Each hybrid has a distinct descendant set.
    names, terms = {}, {}
    for v in reversed(graph.order):
        children = graph.outgoing[v]
        if v in graph.labels:
            names[v] = (graph.labels[v],)
            terms[v] = ("leaf", names[v])
        else:
            names[v] = tuple(sorted({x for u in children for x in names[u]}))
            terms[v] = ("node", tuple(sorted(terms[u] for u in children)))
        if graph.indegree[v] > 1:
            terms[v] = ("hybrid", names[v], terms[v])
    return terms[graph.root]


def check(profile, multi, universe, shapes):
    winner, loss = joint_median(profile, multifurcations=multi)
    assert canonical(winner) in shapes
    data = loss_table(profile)
    assert objective(winner, data) == loss
    assert min(sum(w * raw_distance(a, b) for b, w in data) for a in universe) == loss
    return all(raw_distance(independent_mu(winner), b) for b, w in data if w)


def run():
    rng = random.Random(91271)
    fresh = False
    for n in range(1, 5):
        labels = (4, 8, 15, 16)[:n]
        pool = networks(labels, True)
        for multi in (False, True):
            candidates = networks(labels, multi)
            shapes = set(map(canonical, candidates))
            assert len(shapes) == len(candidates)
            universe = list(map(independent_mu, candidates))
            assert len(set(frozenset(m.items()) for m in universe)) == len(candidates)
            assert all(k == g.representation() for k, g in zip(universe, candidates))
            for g in candidates if n < 4 else rng.sample(candidates, 16):
                winner, score = joint_median([(g, F(3, 7))], multifurcations=multi)
                assert score == 0 and canonical(g) == canonical(winner)
            for _ in range(10):
                profile = [(rng.choice(pool), w) for w in (F(3, 5), 1, 1, F(4, 7), 0)]
                fresh |= check(profile, multi, universe, shapes)
            if n == 4:
                # Shared descendants, a repeated tree key and indegree three.
                outside = Graph(0, ((0, 1), (0, 2), (0, 3), (1, 4), (2, 4),
                                    (3, 4), (1, 5), (2, 6), (3, 7), (4, 8), (8, 9)),
                                dict(zip((5, 6, 7, 9), labels)))
                check([(outside, 4), (pool[19], 2), (pool[-1], 1)], multi, universe, shapes)
    assert fresh
    for bad in ([], [(pool[0], 0)], [(pool[1], -1), (pool[2], 2)],
                [(pool[0], 1), (networks((4,), True)[0], 1)]):
        try:
            joint_median(bad)
        except ValueError:
            continue
        raise AssertionError("Invalid profile accepted")
    print("PASS partition enumeration, witness graphs, direct path sums and weighted optima")


if __name__ == "__main__":
    run()
