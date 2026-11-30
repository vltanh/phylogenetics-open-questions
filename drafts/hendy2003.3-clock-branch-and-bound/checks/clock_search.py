#!/usr/bin/env python3
"""Certified rational branch-and-bound for binary/JC molecular-clock ML.

The unbudgeted search returns a finite-positive model with a certified
absolute likelihood gap or multiplicative ratio, as requested. A budget
may stop earlier, preserving a valid interval but returning status Partial.
No floating-point likelihood, logarithm, root, or optimization oracle is used.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from heapq import heappush, heappop
from itertools import product
import json
from pathlib import Path

from cherry_bound import calculate_bound, normalize, tree_tuple, leaves


def key(tree):
    return (0, tree) if isinstance(tree, int) else (1, key(tree[0]), key(tree[1]))


def canonical(tree):
    if isinstance(tree, int):
        return tree
    a, b = map(canonical, tree)
    return (a, b) if key(a) < key(b) else (b, a)


def insert_taxon(tree, taxon):
    """Insert above every node, including the stem above the root."""
    yield canonical((tree, taxon))
    if not isinstance(tree, int):
        for left in insert_taxon(tree[0], taxon):
            yield canonical((left, tree[1]))
        for right in insert_taxon(tree[1], taxon):
            yield canonical((tree[0], right))


def restrict(tree, keep):
    if isinstance(tree, int):
        return tree if tree in keep else None
    a, b = restrict(tree[0], keep), restrict(tree[1], keep)
    if a is None:
        return b
    if b is None:
        return a
    return canonical((a, b))


def clade(tree):
    return sum(1 << leaf for leaf in leaves(tree))


def internal_clades(tree):
    if isinstance(tree, int):
        return ()
    return internal_clades(tree[0]) + internal_clades(tree[1]) + (clade(tree),)


def interleavings(left, right):
    if not left:
        yield right
    elif not right:
        yield left
    else:
        for rest in interleavings(left[1:], right):
            yield (left[0],) + rest
        for rest in interleavings(left, right[1:]):
            yield (right[0],) + rest


def rankings(tree):
    """Every linear extension of descendant-before-ancestor internal nodes."""
    if isinstance(tree, int):
        yield ()
    else:
        for a in rankings(tree[0]):
            for b in rankings(tree[1]):
                for order in interleavings(a, b):
                    yield order + (clade(tree),)


def validate_ranking(tree, ranking):
    expected = internal_clades(tree)
    if len(ranking) != len(expected) or set(ranking) != set(expected):
        raise ValueError("A ranking must list each internal clade exactly once.")
    positions = {mask: i for i, mask in enumerate(ranking)}
    for a in expected:
        for b in expected:
            if a != b and a & b == a and positions[a] >= positions[b]:
                raise ValueError("Internal descendants must precede their ancestors.")


def edge_intervals(tree, ranking):
    ranks = {mask: i + 1 for i, mask in enumerate(ranking)}
    result = []
    def visit(node):
        if isinstance(node, int):
            return
        upper = ranks[clade(node)]
        for child in node:
            lower = 0 if isinstance(child, int) else ranks[clade(child)]
            result.append((lower, upper))
            visit(child)
    visit(tree)
    return result


def fprod(values):
    out = F(1)
    for value in values:
        out *= value
    return out


def point_probability(tree, ranking, z, pattern, q):
    """Ordered-pattern probability under the actual stationary Markov law."""
    rank = {mask: i + 1 for i, mask in enumerate(ranking)}
    def walk(node):
        if isinstance(node, int):
            return [F(s == pattern[node]) for s in range(q)]
        parent_rank = rank[clade(node)]
        sides = []
        for child in node:
            child_rank = 0 if isinstance(child, int) else rank[clade(child)]
            theta = fprod(z[child_rank:parent_rank])
            values = walk(child)
            mean = sum(values, F(0)) / q
            sides.append([theta * values[s] + (1-theta) * mean for s in range(q)])
        return [sides[0][s] * sides[1][s] for s in range(q)]
    return sum(walk(tree), F(0)) / q


def point_likelihood(tree, ranking, z, histogram, q):
    return fprod(point_probability(tree, ranking, z, p, q) ** n
                 for p, n in histogram.items())


def interval_probability(tree, ranking, lo, hi, pattern, q):
    """Inclusion-preserving nonnegative interval evaluation of Markov pruning."""
    rank = {mask: i + 1 for i, mask in enumerate(ranking)}
    def walk(node):
        if isinstance(node, int):
            return [(F(s == pattern[node]), F(s == pattern[node])) for s in range(q)]
        parent_rank = rank[clade(node)]
        sides = []
        for child in node:
            child_rank = 0 if isinstance(child, int) else rank[clade(child)]
            a, b = fprod(lo[child_rank:parent_rank]), fprod(hi[child_rank:parent_rank])
            values = walk(child)
            side = []
            for s in range(q):
                lower = upper = F(0)
                for v in range(q):
                    if s == v:
                        kl, ku = (1+(q-1)*a)/q, (1+(q-1)*b)/q
                    else:
                        kl, ku = (1-b)/q, (1-a)/q
                    lower += kl * values[v][0]
                    upper += ku * values[v][1]
                side.append((lower, min(F(1), upper)))
            sides.append(side)
        return [(sides[0][s][0]*sides[1][s][0], sides[0][s][1]*sides[1][s][1])
                for s in range(q)]
    values = walk(tree)
    return sum(v[0] for v in values)/q, min(F(1,q), sum(v[1] for v in values)/q)


def parameter_box(tree, ranking, lo, hi, histogram, q, inherited):
    center = tuple((a+b)/2 for a, b in zip(lo, hi))
    value = point_likelihood(tree, ranking, center, histogram, q)
    radius = max((b-a)/2 for a, b in zip(lo, hi))
    m = len(ranking)
    nsites = sum(histogram.values())
    constant = F(nsites*(2*len(leaves(tree))-1)*m)
    interval_upper = fprod(interval_probability(tree, ranking, lo, hi, p, q)[1]**n
                           for p, n in histogram.items())
    upper = min(inherited, interval_upper, value + constant*radius)
    assert F(0) <= value <= upper
    return upper, center, value


def projected_histogram(histogram, k):
    result = Counter()
    for pattern, count in histogram.items():
        result[normalize(pattern[:k])] += count
    return result


def prefix_bound(tree, histogram, k, q):
    data = projected_histogram(histogram, k)
    relative, _trace, _states = calculate_bound(tree, data, tuple(range(k)),
        bits=1 if q == 2 else 2, optimize_order=False,
        pair_model="group" if q == 2 else "jc")
    return relative / q**sum(data.values())


def uniform_depth(n, nsites, epsilon):
    """At this many bisections per coordinate, Lipschitz error is <= epsilon."""
    constant = F(nsites*(2*n-1)*(n-1))
    rounds = 0
    while constant / 2**(rounds+1) > epsilon:
        rounds += 1
    return rounds


def search(histogram, n, q, epsilon=None, seed=None, budget=None, relative_epsilon=None):
    if (epsilon is None) == (relative_epsilon is None):
        raise ValueError("Specify exactly one absolute or relative epsilon.")
    if epsilon is not None and epsilon <= 0:
        raise ValueError("epsilon must be strictly positive.")
    if relative_epsilon is not None and relative_epsilon <= 0:
        raise ValueError("relative epsilon must be strictly positive.")
    if n < 2 or q not in (2, 4) or not histogram or sum(histogram.values()) <= 0:
        raise ValueError("Use at least two taxa, positive site count, and CFN or JC.")
    if budget is not None and (isinstance(budget, bool) or not isinstance(budget, int) or budget < 0):
        raise ValueError("budget must be a nonnegative integer.")
    tree = 0
    for label in range(1, n):
        tree = canonical((tree, label))
    order = next(rankings(tree))
    z = (F(1,2),)*(n-1)
    best = {"tree":tree, "ranking":order, "increments":z,
            "likelihood":point_likelihood(tree, order, z, histogram, q)}
    if seed is not None:
        seed_tree = canonical(tree_tuple(seed["tree"]))
        if sorted(leaves(seed_tree)) != list(range(n)):
            raise ValueError("Seed tree must contain every taxon exactly once.")
        seed_order = tuple(seed["ranking"])
        validate_ranking(seed_tree, seed_order)
        seed_z = tuple(F(x) for x in seed["increments"])
        if len(seed_z) != n-1 or not all(0 < x <= 1 for x in seed_z):
            raise ValueError("Seed increments must lie in (0,1].")
        if not all(0 < fprod(seed_z[a:b]) < 1 for a,b in edge_intervals(seed_tree,seed_order)):
            raise ValueError("Every seed edge must have strictly positive finite length.")
        value = point_likelihood(seed_tree, seed_order, seed_z, histogram, q)
        if value > best["likelihood"]:
            best = {"tree":seed_tree,"ranking":seed_order,"increments":seed_z,"likelihood":value}
    assert best["likelihood"] > 0
    initial_lower = best["likelihood"]
    depth_bound_tolerance = epsilon if epsilon is not None else relative_epsilon*initial_lower
    queue = []
    seen_prefixes = set()
    seen_boxes = set()
    serial = 0
    stats = {"expanded_prefixes":0,"generated_charts":0,"split_boxes":0,
             "pruned_prefixes":0,"pruned_parameter_boxes":0,"evaluated_midpoints":0,
             "processed_nodes":0,"max_parameter_depth":0}
    pruned_prefixes = []
    def push(upper, kind, payload):
        nonlocal serial
        identity = payload if kind == "prefix" else payload[:4]
        seen = seen_prefixes if kind == "prefix" else seen_boxes
        if identity in seen:
            return
        seen.add(identity)
        serial += 1
        heappush(queue, (-upper, serial, kind, payload))
    def make_box(tree, ranking, lo, hi, inherited, depth):
        nonlocal best
        upper, center, value = parameter_box(tree,ranking,lo,hi,histogram,q,inherited)
        stats["evaluated_midpoints"] += 1
        stats["max_parameter_depth"] = max(stats["max_parameter_depth"],depth)
        if value > best["likelihood"]:
            best = {"tree":tree,"ranking":ranking,"increments":center,"likelihood":value}
        if upper < best["likelihood"]:
            stats["pruned_parameter_boxes"] += 1
        else:
            push(upper,"box",(tree,ranking,lo,hi,depth))
    push(F(1,q**sum(histogram.values())),"prefix",(0,1))
    completed = False
    while queue:
        upper = -queue[0][0]
        tolerance = epsilon if epsilon is not None else relative_epsilon*best["likelihood"]
        if upper <= best["likelihood"] + tolerance:
            completed = True
            break
        if budget is not None and stats["processed_nodes"] >= budget:
            break
        neg_upper, _serial, kind, payload = heappop(queue)
        upper = -neg_upper
        stats["processed_nodes"] += 1
        if upper < best["likelihood"]:
            stats["pruned_prefixes" if kind=="prefix" else "pruned_parameter_boxes"] += 1
            if kind=="prefix":
                pruned_prefixes.append({"tree":payload[0],"taxa":payload[1],
                    "upper":str(upper),"incumbent":str(best["likelihood"])})
            continue
        if kind == "prefix":
            current,k = payload
            stats["expanded_prefixes"] += 1
            if k < n:
                for child in insert_taxon(current,k):
                    child_upper = min(upper,prefix_bound(child,histogram,k+1,q))
                    if child_upper < best["likelihood"]:
                        stats["pruned_prefixes"] += 1
                        pruned_prefixes.append({"tree":child,"taxa":k+1,
                            "upper":str(child_upper),"incumbent":str(best["likelihood"])})
                    else:
                        push(child_upper,"prefix",(child,k+1))
            else:
                for ranking in rankings(current):
                    stats["generated_charts"] += 1
                    make_box(current,ranking,(F(0),)*(n-1),(F(1),)*(n-1),upper,0)
        else:
            current,ranking,lo,hi,depth = payload
            axis = max(range(n-1),key=lambda j:hi[j]-lo[j])
            middle = (lo[axis]+hi[axis])/2
            left_hi = list(hi);left_hi[axis] = middle
            right_lo = list(lo);right_lo[axis] = middle
            stats["split_boxes"] += 1
            make_box(current,ranking,lo,tuple(left_hi),upper,depth+1)
            make_box(current,ranking,tuple(right_lo),hi,upper,depth+1)
    if not queue:
        completed = True
    upper = max(best["likelihood"],-queue[0][0] if queue else best["likelihood"])
    gap = upper-best["likelihood"]
    if completed:
        tolerance = epsilon if epsilon is not None else relative_epsilon*best["likelihood"]
        assert gap <= tolerance
    return {"status":"Claimed" if completed else "Partial",
            "epsilon_certificate_complete":completed,
            "model":"CFN" if q==2 else "JC", "taxa":n,
            "site_count":sum(histogram.values()),
            "tolerance_mode":"absolute" if epsilon is not None else "relative",
            "epsilon":str(epsilon) if epsilon is not None else None,
            "relative_epsilon":str(relative_epsilon) if relative_epsilon is not None else None,
            "lower":str(best["likelihood"]),"upper":str(upper),"gap":str(gap),
            "upper_lower_ratio":str(upper/best["likelihood"]),
            "incumbent":{"tree":best["tree"],"ranking":best["ranking"],
                         "increments":list(map(str,best["increments"])),
                         "ordered_likelihood":str(best["likelihood"])},
            "statistics":stats,"pruned_prefix_certificates":pruned_prefixes,
            "initial_lower":str(initial_lower),"depth_bound_tolerance":str(depth_bound_tolerance),
            "uniform_bisection_rounds":uniform_depth(n,sum(histogram.values()),depth_bound_tolerance),
            "interpretation":"Ordered-pattern likelihood; absolute gap or multiplicative ratio as requested; finite-edge supremum; finite-positive incumbent; no exact optimizer or worst-case speedup claim."}


def parse(document):
    n = document.get("taxa")
    if isinstance(n,bool) or not isinstance(n,int) or n < 2:
        raise ValueError("taxa must be an integer at least two.")
    model = document.get("model","CFN")
    if model not in ("CFN","JC"):
        raise ValueError("model must be CFN or JC.")
    q = 2 if model == "CFN" else 4
    histogram = Counter()
    for row in document["patterns"]:
        p,c = row["states"],row["count"]
        if len(p)!=n or any(isinstance(x,bool) or not isinstance(x,int) or not 0<=x<q for x in p):
            raise ValueError("Invalid pattern states.")
        if isinstance(c,bool) or not isinstance(c,int) or c<0:
            raise ValueError("Counts must be nonnegative integers.")
        if c:
            histogram[tuple(p)] += c
    if not histogram:
        raise ValueError("At least one site is required.")
    return histogram,n,q


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input",type=Path)
    tolerance=parser.add_mutually_exclusive_group(required=True)
    tolerance.add_argument("--epsilon",type=F,help="Positive absolute likelihood gap")
    tolerance.add_argument("--relative-epsilon",type=F,help="Positive rho: certify upper/lower <= 1+rho")
    parser.add_argument("--budget",type=int,help="Optional node limit; premature output is explicitly Partial")
    args = parser.parse_args()
    doc=json.loads(args.input.read_text())
    hist,n,q=parse(doc)
    print(json.dumps(search(hist,n,q,args.epsilon,doc.get("seed"),args.budget,args.relative_epsilon),indent=2))


if __name__ == "__main__":
    main()
