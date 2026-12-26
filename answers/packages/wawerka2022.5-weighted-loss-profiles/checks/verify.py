"""Independent finite oracles: switching/LCA and literal unfolded leaf maps."""
from collections import Counter
from functools import lru_cache
from itertools import product
import random

from solver import (Network, demo_network, gene_nodes, tree_cost, exact_profile,
                    relaxed_profile, enumeration_profile, conflict, lcp)


@lru_cache(None)
def shapes(k):
    if k == 1:
        return (None,)
    return tuple((a, b) for i in range(1, k) for a in shapes(i) for b in shapes(k-i))


def label_shape(shape, labels):
    it = iter(labels)
    def go(s):
        return next(it) if s is None else (go(s[0]), go(s[1]))
    return go(shape)


def random_tree_network(leaves, rng):
    cs, labs = {}, {}
    next_id = 0
    def go(xs):
        nonlocal next_id
        v = next_id
        next_id += 1
        if len(xs) == 1:
            cs[v] = ()
            labs[v] = xs[0]
        else:
            rng.shuffle(xs)
            j = rng.randrange(1, len(xs))
            cs[v] = (go(xs[:j]), go(xs[j:]))
        return v
    go(list(leaves))
    return Network(cs, labs).validate()


def add_reticulation(n, rng):
    arcs = [(v, c) for v, cs in n.children.items() for c in cs]
    rng.shuffle(arcs)
    for a, b in arcs:
        for c, d in arcs:
            if (a, b) == (c, d):
                continue
            x, r = max(n.children) + 1, max(n.children) + 2
            cs = dict(n.children)
            cs[a] = tuple(x if z == b else z for z in cs[a])
            cs[c] = tuple(r if z == d else z for z in cs[c])
            cs[x] = (b, r)
            cs[r] = (d,)
            q = Network(cs, dict(n.labels))
            try:
                q.validate()
            except (AssertionError, StopIteration, RecursionError):
                continue
            return q
    return n


def literal_scenarios(gene, network):
    """Enumerate leaf-to-unfolding-occurrence maps, then compute LCAs.

    This uses neither F/B/P recurrence nor the conflict recursion.
    """
    ps, cs = network.parents(), network.children
    paths = {}
    def walk(v, path):
        if v in network.labels:
            paths.setdefault(network.labels[v], []).append(path)
        else:
            for c in cs[v]:
                walk(c, path + (c,))
    walk(network.root(), (network.root(),))
    gs, gl, gr = gene_nodes(gene)
    leaves = list(gl)
    out = {}
    for selected in product(*(paths[gl[g]] for g in leaves)):
        images = dict(zip(leaves, selected))
        dup, length, uses = 0, 0, set()
        for g, children in gs.items():
            if not children:
                continue
            a, b = children
            images[g] = lcp(images[a], images[b])
            assert images[g]
            dup += images[g] == images[a] or images[g] == images[b]
            for child in children:
                path = images[child]
                start = len(images[g]) - 1
                for i in range(start, len(path)-1):
                    u, v = path[i], path[i+1]
                    if i == start:
                        length += 1
                        if len(ps[v]) == 2:
                            uses.add((u, v))
                    elif len(cs[u]) == 2:
                        sibling = next(x for x in cs[u] if x != v)
                        if len(ps[sibling]) != 2:
                            length += 1
                            if len(ps[v]) == 2:
                                uses.add((u, v))
                        else:
                            other = next(p for p in ps[sibling] if p != u)
                            uses.add((other, sibling))
        loss = length - 2 * sum(bool(ch) for ch in gs.values()) + 2 * dup
        assert loss >= 0
        out[dup] = min(out.get(dup, loss), loss)
        if conflict(uses) is None:
            ch = {b: a for a, b in uses}
            choices = {r: ch.get(r, ps[r][0]) for r in network.reticulations()}
            assert tree_cost(gene, network.switched_tree(choices)) == (dup, loss)
    return out


def check_instance(g, n, counts, literal=True):
    local = Counter()
    exact = exact_profile(g, n, local)
    oracle = enumeration_profile(g, n)
    assert set(exact) == oracle, (g, n, exact, oracle)
    for point, tree in exact.items():
        assert tree_cost(g, tree) == point
    counts["instances"] += 1
    counts["switchings"] += 2 ** len(n.reticulations())
    counts["dp_calls"] += local["dp_calls"]
    assert local["dp_calls"] <= 2 ** (len(n.reticulations())+1) - 1
    relaxed = relaxed_profile(g, n)
    if literal:
        enumerated = literal_scenarios(g, n)
        assert {d: w.loss for d, w in relaxed.items()} == enumerated, (g, n, relaxed, enumerated)
        counts["literal_scenario_instances"] += 1
    for _, t in n.all_switchings():
        d, l = tree_cost(g, t)
        assert d in relaxed and relaxed[d].loss <= l
    for alpha, beta in ((0, 0), (0, 1), (1, 0), (1, 1), (2, 1), (1, 3), (17, 5)):
        v = min(alpha*d + beta*l for d, l in exact)
        w = min(alpha*d + beta*l for d, l in oracle)
        assert v == w
        counts["weight_queries"] += 1
    return exact


def main():
    rng = random.Random(20261129)
    counts = Counter()
    n = demo_network()
    for k in range(1, 5):
        for sh in shapes(k):
            for labels in product("abc", repeat=k):
                check_instance(label_shape(sh, labels), n, counts)
    # Both normal and shortcut-containing tree-child networks, and nested blobs.
    fronts = []
    for case in range(100):
        leaves = list("abcdef"[:rng.randrange(3, 7)])
        network = random_tree_network(leaves, rng)
        for _ in range(rng.randrange(1, min(4, len(leaves)))):
            network = add_reticulation(network, rng)
        k = rng.randrange(2, 7)
        sh = rng.choice(shapes(k))
        g = label_shape(sh, [rng.choice(leaves) for _ in range(k)])
        front = check_instance(g, network, counts,
                               literal=(k*len(network.reticulations()) <= 14))
        if len(front) > 1:
            fronts.append((g, network.children, network.labels, sorted(front)))
    # An infinite hand construction, checked at several nontrivial heights.
    for h in range(1, 13):
        cs = {0: (1, 2), 1: (3, 4), 3: (), 4: (5,), 5: (6, 7), 6: (), 7: ()}
        labels = {3: "g", 6: "a", 7: "e"}
        current = 2
        next_id = 8
        for name in ["b"] + ["z" + str(i) for i in range(1, h+1)]:
            leaf, nxt = next_id, next_id+1
            next_id += 2
            cs[current] = (leaf, 4 if name == "z"+str(h) else nxt)
            cs[leaf] = ()
            labels[leaf] = name
            current = nxt
        network = Network(cs, labels).validate()
        gene = (("e", ("b", "a")), "g")
        front = check_instance(gene, network, counts)
        expected = {(1, 2*h+3)} if h <= 2 else {(2, 8), (1, 2*h+3)}
        assert set(front) == expected
        if h >= 3:
            assert (2*h-5)*2 + 8 == (2*h-5) + 2*h+3
            fronts.append((gene, network.children, network.labels, sorted(front)))
    # All host species represented; repeated gene labels create another tradeoff.
    network = Network({0:(1,2),2:(3,4),3:(5,7),4:(6,7),7:(8,),1:(),5:(),6:(),8:()},
                      {1:"a",5:"c",6:"d",8:"b"}).validate()
    gene = ((("b","d"),(("c","a"),"c")),("c",(("c",("d",("b","c"))),"a")))
    front = check_instance(gene, network, counts)
    assert set(front) == {(5,12),(6,11)}
    fronts.append((gene, network.children, network.labels, sorted(front)))
    # Explicit repeated-label and missing-species endpoints.
    assert tree_cost(("a", "a"), (("a", "b"), "c")) == (1, 0)
    assert tree_cost(("a", "b"), (("a", "b"), "c")) == (0, 0)
    print(dict(sorted(counts.items())))
    print("multi-vector examples:", len(fronts))
    if fronts:
        print("first tradeoff witness:", fronts[0])
    print("PASS: independent switching/LCA, literal scenario maps, regular certificates, bounds, weights")


if __name__ == "__main__":
    main()
