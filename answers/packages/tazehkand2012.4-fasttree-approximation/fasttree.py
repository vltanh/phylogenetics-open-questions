#!/usr/bin/env python3
"""Literal static-closeness FastTree (Tazehkand, Hashemi and Poormohammadi).

This is unrelated to the likelihood program by Price et al. The JSON interface
accepts a taxon list and distinct rooted triplets [x,y,z] meaning xy|z.
"""
from __future__ import annotations
import argparse
import itertools
import json
import math
import random


def validate(data, *, allow_unused=False):
    if not isinstance(data, dict):
        raise ValueError("input must be a JSON object")
    taxa = data.get("taxa")
    triples = data.get("triplets")
    if not isinstance(taxa, list) or len(taxa) < 2:
        raise ValueError("taxa must be a list with at least two labels")
    if any(not isinstance(x, str) or not x for x in taxa) or len(set(taxa)) != len(taxa):
        raise ValueError("taxon labels must be distinct nonempty strings")
    if not isinstance(triples, list):
        raise ValueError("triplets must be a list")
    index = {x: i for i, x in enumerate(taxa)}
    normalized = []
    for t in triples:
        if not isinstance(t, list) or len(t) != 3 or any(not isinstance(x, str) or x not in index for x in t):
            raise ValueError("each triplet must contain three taxon labels")
        x, y, z = (index[a] for a in t)
        if len({x, y, z}) != 3:
            raise ValueError("a triplet must use three distinct taxa")
        normalized.append((min(x, y), max(x, y), z))
    if len(set(normalized)) != len(normalized):
        raise ValueError("duplicate triplets, including reversed pair orientations, are forbidden")
    if not normalized:
        raise ValueError("at least one triplet is required")
    if not allow_unused and set(itertools.chain.from_iterable(normalized)) != set(range(len(taxa))):
        raise ValueError("taxa must equal the input leaf union")
    return taxa, normalized


def clusters(tree):
    if isinstance(tree, int):
        return frozenset([tree]), []
    a, ca = clusters(tree[0])
    b, cb = clusters(tree[1])
    c = a | b
    return c, ca + cb + [c]


def displayed(tree, t):
    x, y, z = t
    return any(x in c and y in c and z not in c for c in clusters(tree)[1])


def newick(tree, taxa):
    if isinstance(tree, int):
        return "'" + taxa[tree].replace("'", "''") + "'"
    return "(" + newick(tree[0], taxa) + "," + newick(tree[1], taxa) + ")"


def run(data, seed=0, reverse_ties=False, *, core=0, allow_unused=False):
    taxa, triples = validate(data, allow_unused=allow_unused)
    pairs = list(itertools.combinations(range(len(taxa)), 2))
    weights = dict.fromkeys(pairs, 0)
    for x, y, z in triples:
        weights[x, y] += 1
        weights[min(x, z), max(x, z)] -= 1
        weights[min(y, z), max(y, z)] -= 1
    random.Random(seed).shuffle(pairs)
    pairs.sort(key=lambda p: (-weights[p], p[1] >= core))
    if reverse_ties:
        pairs = [p for _, group in itertools.groupby(pairs, key=lambda p: (weights[p], p[1] >= core))
                 for p in reversed(list(group))]
    parent = list(range(len(taxa)))
    trees = dict(enumerate(range(len(taxa))))
    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    merges = []
    for x, y in pairs:
        a, b = find(x), find(y)
        if a != b:
            trees[a] = (trees[a], trees[b])
            parent[b] = a
            del trees[b]
            merges.append([taxa[x], taxa[y], weights[x, y]])
    tree = trees[find(0)]
    clades = clusters(tree)[1]
    score = sum(any(x in c and y in c and z not in c for c in clades) for x, y, z in triples)
    return {"taxa": len(taxa), "input_triplets": len(triples),
            "displayed_input_triplets": score,
            "retained_fraction": score / len(triples),
            "newick": newick(tree, taxa) + ";", "merges": merges}, tree, weights


def family(n):
    if n < 3:
        raise ValueError("family parameter n must be at least three")
    taxa = ["a"] + [f"x{i}" for i in range(n)] + [f"d{j}" for j in range(2*n)]
    triples = [[f"x{i}", f"x{j}", f"x{k}"]
               for k, i, j in itertools.combinations(range(n), 3)]
    triples += [["a", f"x{i}", f"d{j}"] for i in range(n) for j in range(2*n-i)]
    return {"taxa": taxa, "triplets": triples}


def compatible_witness(n):
    tree = n
    for i in range(n-2, -1, -1):
        tree = (i+1, tree)
    tree = (0, tree)
    for j in range(2*n):
        tree = (tree, n+1+j)
    return tree


def orbit(size):
    if size < 5:
        raise ValueError("the zero family needs at least five leaves")
    m = 4 if size == 5 else 5
    taxa = [f"c{i}" for i in range(m)] + [f"d{j}" for j in range(size - m)]
    requests = [[d, taxa[i], taxa[(i+2) % m]] for d in taxa[m:] for i in range(m)]
    return {"taxa": taxa, "triplets": requests}, m


def orbit_witness(m, size):
    tree = m
    for leaf in [*range(m + 1, size), *range(0, m, 2), *range(1, m, 2)]:
        tree = (tree, leaf)
    return tree


def main():
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--input", help="JSON input file")
    mode.add_argument("--family", type=int, metavar="N", help="construct the proved bad family")
    mode.add_argument("--zero", type=int, metavar="N", help="zero score on N leaves with core pairs first among ties")
    p.add_argument("--allow-unused", action="store_true", help="permit unused declared leaves")
    p.add_argument("--emit-input", action="store_true")
    p.add_argument("--seed", type=int, default=0, help="random tie order seed")
    p.add_argument("--reverse-ties", action="store_true")
    args = p.parse_args()
    try:
        core = 0
        if args.zero is not None:
            data, core = orbit(args.zero)
        elif args.family is not None:
            data = family(args.family)
        else:
            with open(args.input, encoding="utf-8") as stream:
                data = json.load(stream)
        if args.emit_input:
            validate(data, allow_unused=args.allow_unused)
            print(json.dumps(data, indent=2))
            return
        out, _, _ = run(data, args.seed, args.reverse_ties, core=core, allow_unused=args.allow_unused)
        if core:
            out.update({"optimum": (args.zero-core) * (2 if core == 4 else 4),
                        "optimum_witness": newick(orbit_witness(core, args.zero), data["taxa"])+";"})
        if args.family is not None:
            n = args.family
            b, q = n*(3*n+1)//2, math.comb(n, 3)
            out.update({"family_parameter": n, "bulk_triplets": q, "booster_triplets": b,
                        "optimum": b+q, "optimum_over_fasttree": (b+q)/b,
                        "compatible_witness": newick(compatible_witness(n), data["taxa"])+";"})
        print(json.dumps(out, indent=2))
    except (ValueError, OSError, json.JSONDecodeError) as exc:
        p.error(str(exc))


if __name__ == "__main__":
    main()
