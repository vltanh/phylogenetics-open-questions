"""Paired MSC and Jukes-Cantor trials against the QR-STAR reference implementation."""
import argparse
from concurrent.futures import ProcessPoolExecutor
import contextlib
import csv
from io import StringIO
from itertools import combinations
from math import exp, inf
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

import numpy as np
from qrstar import cli
from treeswift import read_tree_newick

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from rooting import adjacency, edge, newick, root_from_newick


def species(n, length, rng):
    E = [(-1, x) for x in range(3)]
    for i in range(3, n):
        a, b = E.pop(rng.integers(len(E)))
        v = 1-i
        E.extend([edge(a, v), edge(b, v), edge(i, v)])
    tree = adjacency(E)
    labels = [f'T{i}' for i in range(n)]
    root = E[rng.integers(len(E))]
    a, b = root

    rates = {u: rng.uniform(.003, .009) for u in sorted(tree)}
    rates[-n] = rng.uniform(.003, .009)
    heights = {}
    children = {-n: (a, b)}

    def visit(u, parent):
        children[u] = sorted(tree[u] - {parent})
        heights[u] = max((visit(x, u) + length for x in children[u]), default=0.)
        return heights[u]

    heights[-n] = max(visit(a, b), visit(b, a)) + length
    # A deterministic serialization at T0, independent of the simulated root.
    encoded = newick(tree, labels, next(e for e in E if 0 in e))
    return E, tree, labels, encoded, root, rates, children, heights


def simulate(n, sites, rates, children, heights, rng):
    # Each live record is a genealogy node and the length accumulated above it.
    extra = rng.uniform(0, .002)

    def population(u, stop):
        start = heights[u]
        lineages = [(u, 0.)] if u >= 0 else []
        for x in children[u]:
            lineages.extend(population(x, start))
        while lineages:
            c = len(lineages)
            end = start + rng.exponential(2/(c*(c-1))) if c > 1 else inf
            if stop == end == inf:
                break
            increment = (min(end, stop)-start)*(rates[u]+extra)
            lineages = [(v, d+increment) for v, d in lineages]
            if end >= stop:
                break
            left = lineages.pop(rng.integers(c))
            right = lineages.pop(rng.integers(c-1))
            lineages.append(((left, right), 0.))
            start = end
        return lineages

    [(gene, _)] = population(-n, inf)
    sequences = np.empty((n, sites), dtype=np.uint8)

    def walk(v, state):
        if isinstance(v, int):
            sequences[v] = state
        else:
            for w, branch in v:
                changed = rng.random(sites) < .75*(1-exp(-4*branch/3))
                child = state.copy()
                child[changed] ^= rng.integers(1, 4, changed.sum(), dtype=np.uint8)
                walk(w, child)

    walk(gene, rng.integers(4, size=sites, dtype=np.uint8))
    mismatch = np.mean(sequences[:, None, :] != sequences[None, :, :], axis=2)
    return -.75*np.log(np.maximum(1-4*mismatch/3, 1e-8))


def nj(matrix, labels):
    """Neighbor joining with negative final limb lengths truncated to zero."""
    n = len(labels)
    dist = {(i, j): matrix[i, j] for i in range(n) for j in range(n)}
    active = list(range(n))
    text = dict(enumerate(labels))
    for v in range(n, 2*n-2):
        count = len(active)
        if count > 3:
            totals = {i: sum(dist[i, j] for j in active) for i in active}
            a, b = min(combinations(active, 2),
                       key=lambda pair: (count-2)*dist[pair]-totals[pair[0]]-totals[pair[1]])
            la = .5*(dist[a, b] + (totals[a]-totals[b])/(count-2))
            limbs = [(a, la), (b, dist[a, b]-la)]
            active.remove(a)
            active.remove(b)
            for i in active:
                dist[i, v] = dist[v, i] = .5*(dist[i, a]+dist[i, b]-dist[a, b])
            dist[v, v] = 0.
            active.append(v)
        else:
            a, b, c = active
            la = .5*(dist[a, b]+dist[a, c]-dist[b, c])
            limbs = [(a, la), (b, dist[a, b]-la), (c, dist[a, c]-la)]
        text[v] = '(' + ','.join(f'{text[node]}:{max(0., d):.17g}' for node, d in limbs) + ')'
    return text[v]+';'


def qr(species_text, genes, work, seed, n=8):
    s = work/'species.tre'
    g = work/'genes.tre'
    s.write_text(species_text+'\n')
    g.write_text('\n'.join(genes)+'\n')
    argv = ['qrstar', '-t', str(s), '-g', str(g), '-sm', 'le', '-c', 'STAR',
            '-abratio', '0', '-coef', '0.01', '-rs', str(seed)]
    out, log = StringIO(), StringIO()
    with patch.object(sys, 'argv', argv), contextlib.redirect_stdout(out), contextlib.redirect_stderr(log):
        cli.run()
    assert f"Size of search space (|R|): {2*n-3}\n" in log.getvalue()
    return out.getvalue().strip().rstrip(';')+';'


def clades(text, n):
    tree = read_tree_newick(text)
    result = set()
    assert len(tree.root.children) == 2
    for node in tree.traverse_postorder():
        node.taxa = (frozenset([node.label]) if node.is_leaf()
                     else frozenset().union(*(v.taxa for v in node.children)))
        if 1 < len(node.taxa) < n:
            result.add(node.taxa)
    assert len(result) == n-2
    return result


def trial(args):
    t, sites, replicate = args
    n, m = 8, 32
    rng = np.random.default_rng([20261215, int(2*t), sites, replicate])
    E, tree, names, S, truth, rates, children, heights = species(n, t, rng)
    genes = [nj(simulate(n, sites, rates, children, heights, rng), names) for _ in range(m)]
    reference = clades(newick(tree, names, truth), n)
    candidates = [clades(newick(tree, names, e), n) for e in E]
    assert sum(c == reference for c in candidates) == 1
    with TemporaryDirectory(dir=os.environ.get('TMPDIR', '.')) as folder:
        baseline = clades(qr(S, genes, Path(folder), 1234+replicate), n)
    assert baseline in candidates
    row = [t, sites, replicate, len(reference-baseline)]
    for disjoint in (True, False):
        call = clades(root_from_newick(S, genes, disjoint=disjoint), n)
        assert call in candidates
        row.append(len(reference-call))
    return row


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, default=1)
    parser.add_argument('--replicates', type=int, default=200)
    args = parser.parse_args()
    if os.environ.get('PYTHONHASHSEED') != '0':
        parser.error('Set PYTHONHASHSEED=0 for deterministic QR sampling')
    jobs = [(t, k, r) for t in (.5, 2., 5.) for k in (500, 5000) for r in range(args.replicates)]
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(['length', 'sites', 'replicate', 'qrstar', 'disjoint', 'pooled'])
    with ProcessPoolExecutor(args.jobs) as pool:
        for row in pool.map(trial, jobs):
            writer.writerow(row)
            sys.stdout.flush()
