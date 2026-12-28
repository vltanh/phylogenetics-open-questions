"""Matched tests of pooled and induced criteria on estimated gene quartets."""
import argparse
import csv
import hashlib
from itertools import combinations
from math import exp
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import numpy as np
from treeswift import read_tree_newick
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scorer import binary_trees, pair_coefficients, pattern_counts, plurality

X = tuple("abcdef")
PAIRS = list(combinations(X, 2))
MASKS = list(combinations(X, 4))
CORE = [MASKS.index(tuple(q)) for q in ("abce", "abdf", "adef", "cdef")]
PAIRINGS = ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2))
BIN_SHA = "75ef11cdeced73fdd9b91771311edcc1d7e11e05247f344573f9522d5aa06051"


def tables():
    coeff, topology = [], []
    for tree in binary_trees(X):
        c = pair_coefficients(tree, frozenset(X))
        coeff.append([int(16*c[e]) for e in PAIRS])
        topology.append([])
        for q in MASKS:
            c = pair_coefficients(tree, frozenset(q))
            topology[-1].append(next(i-1 for i in range(1, 4) if c[q[0], q[i]] == 1/2))
    correct = [1, 0, 2, 2]
    targets = [i for i, row in enumerate(topology) if [row[j] for j in CORE] == correct]
    assert len(targets) == 1
    mask = np.array([[set(e) <= set(q) for e in PAIRS] for q in MASKS], int)
    cross = np.zeros((len(MASKS), 3, len(PAIRS)), int)
    for i, q in enumerate(MASKS):
        for j, (a, b, _, _) in enumerate(PAIRINGS):
            for k, e in enumerate(PAIRS):
                cross[i, j, k] = int(mask[i, k] and len(set(e) & {q[a], q[b]}) == 1)
    return np.array(coeff), np.array(topology), targets[0], mask, cross


def locus(rng, q, t, sites):
    # Each lineage is (time, leaf label or a tuple of daughter lineages).
    def population(pool, start, stop):
        time = start
        while len(pool) > 1:
            n = len(pool)
            time += rng.exponential(2 / (n*(n-1)))
            if time >= stop:
                break
            a = pool.pop(rng.integers(n))
            b = pool.pop(rng.integers(n-1))
            pool.append((time, (a, b)))
        return pool

    def side(pair, third):
        pool = population([(0, x) for x in pair if x in q], 1, 1+t)
        if third in q:
            pool.append((0, third))
        return population(pool, 1+t, 1+2*t)

    root, = population(side("ac", "b") + side("de", "f"), 1+2*t, float("inf"))
    leaves = {}

    def descend(node, parent):
        height, children = node
        if isinstance(children, str):
            leaves[children] = parent
            return
        for child in children:
            copy = exp(-4 * 0.03 * (height - child[0]) / 3)
            descend(child, np.where(rng.random(sites) < copy, parent, rng.integers(4, size=sites)))

    descend(root, rng.integers(4, size=sites))
    y = [leaves[x] for x in q]
    counts = [int(np.sum((y[a] == y[b]) & (y[c] == y[d]) & (y[a] != y[c])))
              for a, b, c, d in PAIRINGS]
    assert counts == pattern_counts(y)
    (call, mark), = plurality(counts, sites, rng=rng)
    return call, int(mark * sites)


def trial(seed, t, masks, loci, sites, data, binary, work):
    coeff, topology, target, mask, cross = data
    rng = np.random.default_rng(seed)
    chosen = rng.choice(masks, loci)
    counts, distance = mask[chosen].sum(0), np.zeros(len(PAIRS), int)
    assert min(counts) > 0
    weighted, unit = np.zeros(len(coeff), int), np.zeros(len(coeff), int)
    unit_counts = np.zeros(len(PAIRS), int)
    lines, blended = [], []
    for j in chosen:
        q = MASKS[j]
        call, value = locus(rng, q, t, sites)
        mismatch = topology[:, j] != call
        weighted += mismatch * value
        unit += mismatch
        unit_counts += cross[j, call]
        distance += value * cross[j, call]
        a, b, c, d = (q[i] for i in PAIRINGS[call])
        lines.append(f"(({a},{b}){value/sites:.12f},{c},{d});")
        blended.append(f"(({a},{b}){(31+value/sites)/32:.12f},{c},{d});")
    pooled = coeff @ (distance / counts)
    def unique(scores):
        return int(np.min(np.delete(scores, target)) - scores[target] > 1e-8)
    result = [unique(v) for v in (pooled, unit, weighted)]
    result += [unique(31*sites*(coeff @ (unit_counts/counts)) + pooled),
               unique(31*sites*unit + weighted)]
    for blend in ((False, True) if binary else ()):
        genes, out = work / f"genes{seed}{blend}", work / f"tree{seed}{blend}"
        with genes.open("x") as f:
            f.write("\n".join(blended if blend else lines) + "\n")
        run([binary, "-i", genes, "-o", out], check=True, capture_output=True, timeout=15)
        tree = read_tree_newick(out.read_text().strip())
        assert sorted(tree.labels(leaves=True, internal=False)) == list(X)
        clades = {frozenset(leaf.label for leaf in node.traverse_leaves())
                  for node in tree.traverse_internal()}
        result.append(int(all(frozenset(z) in clades or frozenset(X)-set(z) in clades
                              for z in ("ac", "de", "abc"))))
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--binary", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--replicates", type=int, default=100)
    args = parser.parse_args()
    if not 0 < args.replicates <= 10000:
        parser.error("Choose between 1 and 10000 independent replicates per cell")
    if args.binary:
        args.binary = args.binary.resolve()
        assert hashlib.sha256(args.binary.read_bytes()).hexdigest() == BIN_SHA
    data = tables()
    with TemporaryDirectory(dir=args.output.parent) as directory, args.output.open("x") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(["mask", "t", "loci", "sites", "seed", "pooled", "unit", "weighted", "pool_blend", "ind_blend"]
                        + (["wastrid", "wastrid_blend"] if args.binary else []))
        for k, (name, masks) in enumerate((("panel", CORE), ("uniform", range(len(MASKS))))):
            for j, t in enumerate((0.5, 2.0, 3.0)):
                for l, sites in enumerate((100, 1000)):
                    results = []
                    for i in range(args.replicates):
                        seed = 70123000 + ((4*k+2*j+l) if j < 2 else (8+2*k+l))*10000 + i
                        row = trial(seed, t, masks, 100, sites, data, args.binary, Path(directory))
                        writer.writerow([name, t, 100, sites, seed, *row])
                        results.append(row)
                    print(name, t, sites, np.mean(results, axis=0), flush=True)


if __name__ == "__main__":
    main()
