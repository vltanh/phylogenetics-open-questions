#!/usr/bin/env python3
"""Algebraic quintet USTAR decoder. No gene-tree/sequence-error guarantee is claimed.

Input JSON: {"distance_matrix": [[...],...], "labels": ["a",...,"e"]}
Distances count graph edges. Add one off diagonal to NJst's node-count matrix first.
All 105 rooted labelled quintet models are considered. Each uses its explicit
inverse; candidates are ranked by residual, not by a least-squares optimization.
"""
from __future__ import annotations

import argparse
import itertools
import json
import math
import sys

PAIRS = list(itertools.combinations(range(5), 2))
INDEX = {p: i for i, p in enumerate(PAIRS)}
COMPLEMENT = [tuple(INDEX[e] for e in itertools.combinations(sorted(set(range(5))-set(p)), 2))
              for p in PAIRS]
ROOTS = ("a", "b", "c", "d", "e", "ab", "de")


def forward(shape, x, y, z):
    if shape == "cat":
        v, u, t = x*y**3, x*y, x*y**3*z**6
        return [1-t/45-v/9-2*x/3, -t/45-v/9+x/3,
                -t/45+v/18+u/6, t/30+u/6,
                -t/45-v/9+x/3, -t/45+v/18+u/6, t/30+u/6,
                -t/45+v/18-u/6+y/3, t/30-u/6+y/3,
                1+t/30+v/6-u/3-2*y/3]
    if shape == "bal":
        t, u, b = x*y**3*z, x*y*z, y*z
        return [1-2*t/15-2*x/3, -2*t/15+x/3,
                t/30+u/6, t/30+u/6, -2*t/15+x/3,
                t/30+u/6, t/30+u/6,
                t/30-u/6+b/3, t/30-u/6+b/3,
                1+t/5-u/3-2*b/3]
    if shape == "pc":
        u, t = x*y, x*y*z**6
        return [1-t/45-u/9-2*x/3, t/30-u/6+x/3,
                -t/45+2*u/9, -t/45+2*u/9, t/30-u/6+x/3,
                -t/45+2*u/9, -t/45+2*u/9,
                t/30-u/6+y/3, t/30-u/6+y/3,
                1-t/45-u/9-2*y/3]
    raise ValueError("shape must be cat, bal, or pc")


def to_distance(q):
    degree = [sum(q[i] for i, p in enumerate(PAIRS) if a in p) for a in range(5)]
    return [2+degree[a]+degree[b]-2*q[i] for i, (a,b) in enumerate(PAIRS)]


def to_splits(d):
    return [5-sum(d[j] for j in c)/2 for c in COMPLEMENT]


def relabel(data, labels):
    """Pull data back along the label list: output[i,j]=input[labels[i],labels[j]]."""
    return [data[INDEX[tuple(sorted((labels[a], labels[b])))]] for a,b in PAIRS]


def reverse(data):
    return relabel(data, (4,3,2,1,0))


def swap_de(data):
    return relabel(data, (0,1,2,4,3))


def model(root, x, y, z):
    if root == "a": return reverse(forward("cat", x,y,z))
    if root == "b": return reverse(swap_de(forward("cat", x,y,z)))
    if root == "c": return forward("pc", x,y,z)
    if root == "d": return swap_de(forward("cat", x,y,z))
    if root == "e": return forward("cat", x,y,z)
    if root == "ab": return reverse(forward("bal", x,y,z))
    if root == "de": return forward("bal", x,y,z)
    raise ValueError(root)


def signals(q):
    return q[1]-q[4], q[7]-q[8], q[0]+q[1]+q[4]-q[9]-q[7]-q[8]


def canonical_data(root, q):
    if root == "a": return "cat", reverse(q), (4,3,2,1,0)
    if root == "b": return "cat", swap_de(reverse(q)), (4,3,2,0,1)
    if root == "c": return "pc", q, (0,1,2,3,4)
    if root == "d": return "cat", swap_de(q), (0,1,2,4,3)
    if root == "e": return "cat", q, (0,1,2,3,4)
    if root == "ab": return "bal", reverse(q), (4,3,2,1,0)
    if root == "de": return "bal", q, (0,1,2,3,4)
    raise ValueError(root)


def inverse(shape, q):
    """Return X,Y,Z. Reject values outside the strict positive finite model."""
    if shape == "cat":
        x = 1-q[0]+q[1]
        v = (5*x-15*q[1])/2+3*(q[2]-q[3])
        t = v-18*(q[2]-q[3])
        u = 6*q[3]-t/5
        y = 3*(q[7]-q[2])+u
        z6 = t/v
        if z6 <= 0: raise ValueError("nonpositive recovered Z^6")
        z = float(z6)**(1/6)
    elif shape == "bal":
        x = 1-q[0]+q[1]
        t = 5*(x-3*q[1])/2
        u = 6*q[2]-t/5
        y2, z2 = t/u, u**3/(x*x*t)
        if y2 <= 0 or z2 <= 0: raise ValueError("nonpositive recovered square")
        y, z = math.sqrt(y2), math.sqrt(z2)
    elif shape == "pc":
        a, b = 3*(1-q[0]+q[2]), 3*(1-q[9]+q[2])
        delta = (a-b)/2
        h = math.sqrt(delta*delta+2*a+2*b+4)
        x, y = (h+delta-2)/2, (h-delta-2)/2
        z6 = 10-45*q[2]/(x*y)
        if z6 <= 0: raise ValueError("nonpositive recovered Z^6")
        z = float(z6)**(1/6)
    else:
        raise ValueError(shape)
    result = tuple(map(float, (x,y,z)))
    if not all(math.isfinite(v) and 0 < v < 1 for v in result):
        raise ValueError("candidate has a nonpositive, zero, or infinite internal length")
    return result


def skeletons():
    """Each of the fifteen unordered disjoint cherry pairs, once."""
    for i, a in enumerate(PAIRS):
        for b in PAIRS[i+1:]:
            if set(a).isdisjoint(b):
                middle = next(iter(set(range(5))-set(a)-set(b)))
                yield (*a,middle,*b)


def newick(shape, labels, lengths):
    a,b,c,d,e = labels
    x,y,z = (format(v,".12g") for v in lengths)
    if shape == "cat": return f"(((({a},{b}):{x},{c}):{y},{d}):{z},{e});"
    if shape == "bal": return f"((({a},{b}):{x},{c}):{y},({d},{e}):{z});"
    return f"((({a},{b}):{x},({d},{e}):{y}):{z},{c});"


def candidates(d, labels=None):
    labels = labels or list("abcde")
    q = to_splits(d)
    out = []
    for skeleton in skeletons():
        local_q = relabel(q, skeleton)
        local_d = relabel(d, skeleton)
        for root in ROOTS:
            shape, canonical_q, order = canonical_data(root, local_q)
            try:
                params = inverse(shape, canonical_q)
            except (ValueError, ZeroDivisionError, OverflowError):
                continue
            fitted_d = to_distance(model(root, *params))
            residual = max(abs(x-y) for x,y in zip(fitted_d, local_d))
            names = [labels[skeleton[i]] for i in order]
            lengths = [-math.log(x) for x in params]
            out.append({"shape":shape,"root_in_skeleton":root,
                        "skeleton_order":[labels[i] for i in skeleton],
                        "canonical_order":names,"exponentials":params,
                        "internal_lengths":lengths,"max_distance_residual":residual,
                        "newick":newick(shape,names,lengths)})
    return sorted(out,key=lambda x:x["max_distance_residual"])


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", nargs="?", help="JSON input, or stdin if omitted")
    parser.add_argument("--limit",type=int,default=3)
    parser.add_argument("--tolerance",type=float,default=1e-9)
    args=parser.parse_args()
    data=json.load(open(args.input) if args.input else sys.stdin)
    matrix=data["distance_matrix"]
    if len(matrix)!=5 or any(len(row)!=5 for row in matrix):
        raise SystemExit("distance_matrix must be 5 by 5")
    if any(abs(matrix[i][i])>1e-12 for i in range(5)):
        raise SystemExit("distance_matrix must have a zero diagonal")
    if any(abs(matrix[i][j]-matrix[j][i])>1e-12 for i,j in PAIRS):
        raise SystemExit("distance_matrix must be symmetric")
    d=[float(matrix[a][b]) for a,b in PAIRS]
    out=candidates(d,data.get("labels"))
    report={"distance_convention":"unit graph edges",
            "split_order":["".join(str(i) for i in p) for p in PAIRS],
            "split_marginals":to_splits(d),
            "within_requested_residual":bool(out and out[0]["max_distance_residual"]<=args.tolerance),
            "method":"explicit algebraic inverse candidates, ranked by residual; no least-squares optimization",
            "scope":"five distinct taxa, binary complete input gene trees; exact model recovery theorem applies to population summaries",
            "candidates":out[:args.limit]}
    json.dump(report,sys.stdout,indent=2)
    print()


if __name__ == "__main__": main()
