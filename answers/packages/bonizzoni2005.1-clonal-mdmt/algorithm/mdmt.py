#!/usr/bin/env python3
"""Exact MDMT on singleton spines with a clonal terminal subtree.

Input JSON: {"p": 3, "clone": [1, [1, null, null], [1, null, null]]}.
null is a clonal leaf; [weight,left,right] is a clonal internal node.
All clonal leaves have label "a"; spine species are "b1",...,"bp".
No dependencies beyond Python 3's standard library.
"""
import argparse
import json
import sys


def freeze(raw):
    if raw is None:
        return None
    if not isinstance(raw, list) or len(raw) != 3:
        raise ValueError("clone must be null or [nonnegative_integer,left,right]")
    w, left, right = raw
    if type(w) is not int or w < 0:
        raise ValueError("duplication weights must be nonnegative integers")
    return w, freeze(left), freeze(right)


def table(tree, p):
    """Store p+1 entries once per tree node; return costs plus child tables."""
    if tree is None:
        return [0] * (p + 1), None, None
    w, left, right = tree
    lt, rt = table(left, p), table(right, p)
    row = [w + lt[0][0] + rt[0][0]]
    for k in range(1, p + 1):
        row.append(min(w + lt[0][k] + rt[0][k],
                       lt[0][k - 1] + rt[0][k - 1]))
    return row, lt, rt


def canonical_species(p):
    result = "a"
    for j in reversed(range(p)):
        result = (f"b{j+1}", result)
    return result


def gene_tree(p, tree):
    def clonal(t):
        if t is None:
            return "a"
        w, left, right = t
        return w, clonal(left), clonal(right)
    result = clonal(tree)
    for j in reversed(range(p)):
        result = 1, f"b{j+1}", result
    return result


def solve(p, tree):
    if type(p) is not int or p < 0:
        raise ValueError("p must be a nonnegative integer")
    tab = table(tree, p)
    best_k = min(range(p + 1), key=lambda k: k + tab[0][k])
    optimum = best_k + tab[0][best_k]
    mapping = {}
    for j in range(p):
        mapping["1" * j] = "1" * max(0, j - best_k)
        mapping["1" * j + "0"] = "1" * j + "0"

    def put(t, ttab, gp, depth, budget):
        if t is None:
            mapping[gp] = "1" * p
            return
        w, left, right = t
        mapping[gp] = "1" * depth
        dup = w + ttab[1][0][budget] + ttab[2][0][budget]
        split = (ttab[1][0][budget - 1] + ttab[2][0][budget - 1]
                 if budget else None)
        use_split = split is not None and split <= dup
        child_depth = depth + int(use_split)
        child_budget = budget - int(use_split)
        put(left, ttab[1], gp + "0", child_depth, child_budget)
        put(right, ttab[2], gp + "1", child_depth, child_budget)

    put(tree, tab, "1" * p, p - best_k, best_k)
    return {"optimum": optimum, "spine_budget": best_k,
            "species_tree": canonical_species(p),
            "gene_tree": gene_tree(p, tree), "mapping": mapping,
            "clonal_costs": tab[0]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", nargs="?", help="JSON input file; default stdin")
    args = parser.parse_args()
    if args.input:
        with open(args.input, encoding="utf8") as stream:
            raw = json.load(stream)
    else:
        raw = json.load(sys.stdin)
    print(json.dumps(solve(raw["p"], freeze(raw["clone"])), indent=2))


if __name__ == "__main__":
    main()
