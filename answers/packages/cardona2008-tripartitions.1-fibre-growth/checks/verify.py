"""Check individual fibres, weighted descriptors, completions and insertion families."""

from collections import Counter
from graphlib import TopologicalSorter
from itertools import combinations, permutations, product
from math import comb, factorial, isqrt, prod
from pathlib import Path
import sys
import json


def reduction(k, donor_count=None):
    root, p, g, a, c = range(5)
    donor_count = k if donor_count is None else donor_count
    boundary = 5 + donor_count
    donors = list(range(5, boundary))
    spine = list(range(boundary, boundary + k))
    targets = list(range(boundary + k, boundary + 2 * k))
    target_leaves = list(range(boundary + 2 * k, boundary + 3 * k))
    order = [root, *donors, p, g, *spine, *targets, a, c, *target_leaves]
    leaves = {a, c, *target_leaves}
    arcs = {
        (p, a), (p, g),
        *zip([root, *donors], [*donors, p]), *zip([g, *spine], [*spine, c]),
        *zip(spine, targets), *zip(targets, target_leaves),
    }
    return order, leaves, arcs, donors, targets


def relations(order, arcs):
    children = {v: set() for v in order}
    parents = {v: set() for v in order}
    for u, v in arcs:
        children[u].add(v)
        parents[v].add(u)
    reachable = {}
    for v in reversed(order):
        reachable[v] = {v}.union(*(reachable[w] for w in children[v]))
    dominates = {}
    for v in order:
        dominates[v] = {v} | (set.intersection(*(dominates[u] for u in parents[v]))
                               if parents[v] else set())
    return parents, children, reachable, dominates


def arc_profiles(leaves, arcs, reachable, dominates):
    canonical_label = {leaf: i for i, leaf in enumerate(sorted(leaves))}
    by_vertex = {
        v: (frozenset(canonical_label[x] for x in reachable[v] & leaves),
            frozenset(canonical_label[x] for x in leaves if v in dominates[x]))
        for v in reachable
    }
    return Counter(by_vertex[v] for u, v in arcs)


def check(k):
    root, p, g, a, _c = range(5)
    order, leaves, arcs, donors, targets = reduction(k)
    _, _, base_reaches, _ = relations(order, arcs)
    root_completion = arcs | {(root, g)} | set(zip(donors, targets))
    _, _, reaches, dominates = relations(order, root_completion)
    target_profile = arc_profiles(leaves, root_completion, reaches, dominates)
    valid = 0
    same_set = 0
    same_multiset = 0
    donor_assignments = set()

    # Each binary completion keeps the Hasse arcs. Each target vertex
    # must receive an arc, since its only descendant is already a child.
    # Exactly one of the donors and the common merge is the remaining head.
    for extra_head in [*donors, g]:
        senders = [root, *(v for v in [*donors, g] if v != extra_head)]
        for receivers in permutations([extra_head, *targets]):
            added = set(zip(senders, receivers))
            if any((u, v) in arcs or v == u or v not in base_reaches[u] for u, v in added):
                continue
            completion = arcs | added
            parents, children, reaches, dominates = relations(order, completion)
            if any(children[u] and all(len(parents[v]) == 2 for v in children[u])
                   for u in order):
                continue
            assert len(children[root]) == 2
            assert all((len(parents[v]), len(children[v])) in {(1, 2), (2, 1)}
                       for v in order if v != root and v not in leaves)
            assert reaches == base_reaches
            valid += 1
            assert extra_head == g
            multiset = arc_profiles(leaves, completion, reaches, dominates)
            same_set += multiset.keys() == target_profile.keys()
            same_multiset += multiset == target_profile
            if multiset == target_profile:
                assert (root, g) in added
                parent_chain = [p]
                while parent_chain[-1] != root:
                    (previous,) = parents[parent_chain[-1]]
                    parent_chain.append(previous)
                assert parent_chain == [p, *reversed(donors), root]
                assert parents[a] == {p}
                donor_assignments.add(tuple(receivers[1:]))
    assert valid == factorial(k + 1)
    assert same_set == same_multiset == len(donor_assignments) == factorial(k)
    return {
        "taxa": k + 2,
        "tree_child_completions": valid,
        "common_set": same_set,
        "common_multiset": same_multiset,
    }


def check_unbounded_indegree():
    root, _, g, _, _ = range(5)
    common_set = None
    results = []
    for m in range(1, 6):
        order, leaves, arcs, donors, targets = reduction(2, donor_count=2 * m)
        profiles = set()
        for first_group in combinations(donors, m):
            first_group = set(first_group)
            completion = arcs | {(root, g)} | {
                (u, targets[0] if u in first_group else targets[1]) for u in donors
            }
            parents, children, reaches, dominates = relations(order, completion)
            assert all(len(parents[h]) == m + 1 for h in targets)
            assert all(not children[v] or any(len(parents[w]) == 1 for w in children[v])
                       for v in order)
            profiles.add(frozenset(arc_profiles(leaves, completion, reaches, dominates).items()))
        (profile,) = profiles
        current = {key for key, _ in profile}
        if common_set is None:
            common_set = current
        else:
            assert current == common_set
        results.append({"donors_per_target": m, "networks": comb(2 * m, m)})
    return results



class Network:
    """Integer vertices and ordered leaf labels, with an isomorphism key."""

    def __init__(self, leaves, arcs, binary=True):
        self.leaves = tuple(leaves)
        self.arcs = set(arcs)
        before = {}
        for a, b in arcs:
            before.setdefault(b, set()).add(a)
        self.order = tuple(TopologicalSorter(before).static_order())
        self.pa, self.ch, self.r, self.dom = relations(self.order, self.arcs)
        root, = (v for v in self.order if not self.pa[v])
        self.root = root
        assert len(self.ch[root]) == 2 and set(self.r[root]) == set(self.order)
        assert set(leaves) == {v for v in self.order if not self.ch[v]}
        assert len(set(leaves)) == len(leaves)
        depth = {}
        self.key = {}
        for v in self.order:
            a, b = len(self.pa[v]), len(self.ch[v])
            if b:
                assert any(len(self.pa[x]) == 1 for x in self.ch[v])
                if a <= 1:
                    assert b == 2
                else:
                    assert b == 1 and (not binary or a == 2)
            else:
                assert a == 1
            depth[v] = max([depth[x] + 1 for x in self.pa[v]], default=0)
            self.key[v] = (tuple(i for i, x in enumerate(leaves) if x in self.r[v]),
                           tuple(i for i, x in enumerate(leaves) if v in self.dom[x]))
            assert self.key[v][1]
        order_key = {v: (self.key[v][0], depth[v]) for v in self.order}
        assert len(set(order_key.values())) == len(self.order)
        index = {v: i for i, v in enumerate(sorted(self.order, key=order_key.get))}
        self.identity = (tuple(index[x] for x in leaves),
                         frozenset((index[x], index[y]) for x, y in arcs))

    def descriptors(self, brute=False):
        def all_paths(v, x):
            if v == x:
                yield (v,)
            for w in self.ch[v]:
                for rest in all_paths(w, x):
                    yield (v,) + rest

        hybrid = {v for v in self.order if len(self.pa[v]) > 1}
        weight = {}
        detail = [{}, {}, {}]
        for v in reversed(self.order):
            cluster, strict = self.key[v]
            values = []
            for i in cluster:
                x = self.leaves[i]
                if v == x:
                    w = 0
                else:
                    w = int(v in hybrid) + max(weight[y, i] for y in self.ch[v]
                                               if i in self.key[y][0])
                if brute:
                    assert w == max(len(set(path) & hybrid) for path in all_paths(v, x))
                weight[v, i] = w
                values.append((i, w))
            detail[0][v] = self.key[v]
            detail[1][v] = (self.key[v], tuple(p for p in values if p[0] not in strict))
            detail[2][v] = (self.key[v], tuple(values))
        bags = tuple(Counter(d[v] for _, v in self.arcs) for d in detail)
        return tuple(frozenset(d) for d in bags), tuple(frozenset(d.items()) for d in bags)

    def insertions(self):
        """Insert one shortcut or cross arc by subdivision, allowing a new root."""
        d = max(self.order) + 1
        h = d + 1
        ordinary = [(a, b) for a, b in self.arcs if len(self.pa[b]) == 1]
        for p, y in ordinary:
            if len(self.ch[p]) < 2 or any(len(self.pa[x]) > 1 for x in self.ch[p]):
                continue
            for a, b in [*ordinary, (None, self.root)]:
                if b == y or a in self.r[y]:
                    continue
                arcs = self.arcs - {(p, y), (a, b)}
                arcs.update({(p, h), (h, y), (d, h), (d, b)})
                if a is not None:
                    arcs.add((a, d))
                yield Network(self.leaves, arcs)

    def permanent(self):
        shortcuts = [(a, b) for a, b in self.arcs
                     if any(b in self.r[y] for y in self.ch[a] - {b})]
        rows = []
        for a, b in shortcuts:
            p, = self.pa[b] - {a}
            rows.append({x for x, _ in shortcuts if p in self.r[x] and p != x and
                         self.dom[b] == {b} | (self.dom[p] & self.dom[x])})
        return sum(all(x in row for x, row in zip(cols, rows))
                   for cols in permutations(a for a, _ in shortcuts))

    def recover(self, support, masses):
        labels = tuple(range(len(self.leaves)))
        keys = set(support) | {(labels, labels)}

        def above(x, y):
            return set(y[0]) < set(x[0]) or (x[0] == y[0] and set(y[1]) < set(x[1]))

        for k in keys:
            preds = {p for p in keys if above(p, k)}
            preds = {p for p in preds if not any(above(p, q) for q in preds)}
            if not preds:
                first = 0
            elif any(set(p[1]) & set(k[1]) for p in preds):
                first = 1
            else:
                first = 2
            block = [v for v, key in self.key.items() if key == k]
            assert len(block) == masses.get(k, 0) + 1 - first
            assert [len(self.pa[v]) for v in block] == [first] + [1] * (len(block) - 1)


def trees(n):
    row = [Network(range(2), {(2, 0), (2, 1)})]
    for k in range(2, n):
        result = []
        for g in row:
            leaf = max(g.order) + 1
            fork = leaf + 1
            for a, b in [*g.arcs, (None, g.root)]:
                arcs = (g.arcs - {(a, b)}) | {(fork, b), (fork, leaf)}
                if a is not None:
                    arcs.add((a, fork))
                result.append(Network([*g.leaves, leaf], arcs))
        row = result
    return row


def exhaustive(n):
    row = trees(n)
    assert len(row) == prod(range(1, 2*n - 2, 2)) == len({g.identity for g in row})
    supports, masses, perms = {}, {}, {}
    set_sizes, bag_sizes = Counter(), Counter()
    levels = []
    while row:
        levels.append(len(row))
        following = {}
        for g in row:
            s, m = g.descriptors(brute=True)
            g.recover(s[0], dict(m[0]))
            assert supports.setdefault(s[0], s) == s
            assert masses.setdefault(m[0], m) == m
            count = g.permanent()
            assert perms.setdefault(m[0], count) == count
            set_sizes[s[0]] += 1
            bag_sizes[m[0]] += 1
            for t in g.insertions():
                following[t.identity] = t
        row = list(following.values())
    assert dict(bag_sizes) == perms
    assert len(levels) == n
    sets, bags = max(set_sizes.values()), max(bag_sizes.values())
    assert sets <= prod(range(1, 2*n, 2))
    assert bags == factorial(n - 2)
    return {"taxa": n, "by_reticulation_count": levels, "max_set": sets, "max_multiset": bags}


def layers(layout, pivots):
    m = len(layout) // 2
    arcs = set()
    leaves = [2*m]
    for i in range(m):
        s, p = layout.index(~i), layout.index(i)
        gate = 2*m + 1 + i
        leaf = gate + m
        leaves.append(leaf)
        arcs.update({(s, gate), (p, gate), (s, s+1)})
        if i in pivots:
            arcs.update({(gate, p+1), (p, leaf)})
        else:
            arcs.update({(gate, leaf), (p, p+1)})
    return Network(leaves, arcs)


def compositions(m):
    if not m:
        yield []
    for b in range(1, m+1):
        for rest in compositions(m-b):
            yield [b-1] + rest


def layouts(blocks):
    row, pivots = [[]], set()
    vol = 1
    for b in blocks:
        k = len(row[0]) // 2
        pivots.add(k)
        row = [[~k] + w + [k] for w in row]
        for j in range(b):
            i = k + 1 + j
            row = [w[:q] + [~i] + w[q:] + [i] for w in row for q in range(1, w.index(k)+1)]
            vol *= 2*k + 1 + j
    assert len(row) == vol
    return row, pivots


def layer_test(m):
    best = 0
    for blocks in compositions(m):
        words, pivots = layouts(blocks)
        keys, seen = set(), set()
        for w in words:
            g = layers(w, pivots)
            keys.add(g.descriptors()[0])
            seen.add(g.identity)
        assert len(keys) == 1 and len(seen) == len(words)
        best = max(best, len(words))
    assert best * (2*m+1)**(2*isqrt(m)+1) >= prod(range(1, 2*m, 2))
    return {"pairs": m, "best_layout_product": best}


def word_test(k, maxlen):
    support = set()
    sizes = []
    for m in range(maxlen+1):
        order, leaves, arcs, donors, targets = reduction(k, donor_count=k+m)
        histograms, seen, sizes_by_bag = {}, set(), Counter()
        for w in product([2, *targets], repeat=m):
            jumps = set(zip(donors, [*targets, *w])) | {(0, 2)}
            g = Network(sorted(leaves), arcs | jumps, binary=False)
            assert len(order) == len(g.order) == m+4*k+5
            s, t = g.descriptors(brute=(m <= 2))
            support.add(s)
            seen.add(g.identity)
            histogram = frozenset(Counter(w).items())
            assert histograms.setdefault(histogram, t) == t
            sizes_by_bag[t] += 1
        assert len(seen) == (k+1)**m
        largest = max(sizes_by_bag.values())
        assert largest * (k+m+2)**(k+1) >= len(seen)
        sizes.append(largest)
    assert len(support) == 1
    return {"taxa": k+2, "max_by_extra_length": sizes}


if __name__ == "__main__":
    data = {
        "binary": [check(k) for k in range(1, 7)],
        "unbounded_indegree_on_four_taxa": check_unbounded_indegree(),
        "all_binary_tree_child": [exhaustive(n) for n in range(2, 5)],
        "pivots": [layer_test(m) for m in range(1, 8)],
        "words": [word_test(k, 5) for k in range(4)],
    }
    result = json.dumps(data, indent=2) + "\n"
    if sys.argv[1:] == ["--emit"]:
        print(result, end="")
    elif len(sys.argv) != 1:
        raise SystemExit("usage: python3 -B checks/verify.py [--emit]")
    else:
        assert Path(__file__).with_name("results.json").read_text() == result
        print("Descriptor, matching, completion and insertion checks passed.")
