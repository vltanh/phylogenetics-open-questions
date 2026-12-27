"""Enumerate the binary tree-child completions of the example reachability orders."""

from collections import Counter
from itertools import combinations, permutations
from math import comb, factorial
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
        (root, donors[0]), (donors[-1], p), (p, a), (p, g),
        (g, spine[0]), (spine[-1], c),
        *zip(donors, donors[1:]), *zip(spine, spine[1:]),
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


if __name__ == "__main__":
    print(json.dumps({"binary": [check(k) for k in range(1, 7)],
                      "unbounded_indegree_on_four_taxa": check_unbounded_indegree()}, indent=2))
