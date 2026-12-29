"""Resolve weighted quartet calls locally, then reconstruct by QDS."""

import argparse
import json
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path

MATES = ((1, 0, 3, 2), (2, 3, 0, 1), (3, 2, 1, 0))


def parse(data):
    taxa = data["taxa"]
    if not isinstance(taxa, list) or len(taxa) < 4 or not all(
        isinstance(s, str) and s for s in taxa
    ) or len(taxa) != len(set(taxa)):
        raise ValueError("Supply a list of distinct nonempty taxon names of size at least four")
    index = {name: i for i, name in enumerate(taxa)}
    reports = {}
    if not isinstance(data["reports"], list):
        raise ValueError("Use a list of reports")
    for call in data["reports"]:
        pairs = call["pairs"]
        if (not isinstance(pairs, list) or len(pairs) != 2 or
                any(not isinstance(p, list) or len(p) != 2 for p in pairs)):
            raise ValueError("A report requires two taxon pairs")
        a, b = [[index[x] for x in p] for p in pairs]
        quad = tuple(sorted(a + b))
        if quad in reports or len(set(quad)) != 4:
            raise ValueError("Use distinct taxa and at most one call per four-set")
        y = next(
            quad.index(i) - 1 for i in (a if quad[0] in a else b) if i != quad[0]
        )
        w = F(str(call["confidence"]))
        if w < 0:
            raise ValueError("Confidences must be nonnegative")
        reports[quad] = (y, w)
    for quad in combinations(range(len(taxa)), 4):
        reports.setdefault(quad, (0, F(0)))
    return taxa, reports


def scores(n, reports, target):
    """Minimize mismatch independently for each external taxon."""
    direct, weight = reports[target]
    result = [F(0) if q == direct else weight for q in range(3)]
    for e in range(n):
        if e in target:
            continue
        calls = []
        for i in range(4):
            quad = tuple(sorted(target[:i] + target[i + 1:] + (e,)))
            y, w = reports[quad]
            calls.append((target.index(quad[MATES[y][quad.index(e)]]), w))
        for q, mate in enumerate(MATES):
            result[q] += min(
                sum(w for i, (j, w) in enumerate(calls)
                    if j != (mate[i] if p == i or p is None else p))
                for p in (None, 0, 1, 2, 3)
            )
    return result


def qds(n, decoded):
    d = [[0 if a == b else 2 * n - 4 for a in range(n)] for b in range(n)]
    for quad, q in decoded.items():
        for i, j in combinations(range(4), 2):
            if MATES[q][i] != j:
                a, b = quad[i], quad[j]
                d[a][b] += 2
                d[b][a] += 2
    return d


def neighbor_join(matrix):
    """Return the unrooted topology with leaves indexed as in the matrix."""
    n = len(matrix)
    nodes = list(range(n))
    d = {(i, j): F(matrix[i][j]) for i in nodes for j in nodes}
    edges = []
    while len(nodes) > 3:
        total = {i: sum(d[i, j] for j in nodes) for i in nodes}
        a, b = min(combinations(nodes, 2), key=lambda p:
                   (len(nodes) - 2) * d[p] - total[p[0]] - total[p[1]])
        v = nodes[-1] + 1
        edges.extend([(a, v), (b, v)])
        nodes.remove(a)
        nodes.remove(b)
        for j in nodes:
            d[v, j] = d[j, v] = (d[a, j] + d[b, j] - d[a, b]) / 2
        d[v, v] = F(0)
        nodes.append(v)
    edges.extend((x, nodes[-1] + 1) for x in nodes)
    return edges


def displays(n, edges, decoded):
    """Test the requested quartet paths on the returned binary tree."""
    adj = [[] for _ in range(2 * n - 2)]
    for i, j in edges:
        adj[i].append(j)
        adj[j].append(i)
    distance = {}
    for i in range(n):
        stack = [(i, None, 0)]
        while stack:
            v, parent, length = stack.pop()
            if v < n:
                distance[i, v] = length
            stack.extend((x, v, length + 1) for x in adj[v] if x != parent)
    for (a, b, c, d), q in decoded.items():
        sums = (distance[a, b] + distance[c, d], distance[a, c] + distance[b, d],
                distance[a, d] + distance[b, c])
        if any(sums[q] >= sums[j] for j in range(3) if j != q):
            return False
    return True


def infer(data):
    taxa, reports = parse(data)
    n = len(taxa)
    local = {quad: scores(n, reports, quad) for quad in reports}
    decoded = {quad: min(range(3), key=s.__getitem__) for quad, s in local.items()}
    loss = sum((w for quad, (y, w) in reports.items() if y != decoded[quad]), F(0))
    lower = min(v for quad, s in local.items() for q, v in enumerate(s)
                if q != decoded[quad])
    d = qds(n, decoded)
    tree = neighbor_join(d)
    compatible = displays(n, tree, decoded)
    return {
        "taxa": taxa, "matrix": d, "tree_edges": tree,
        "displays_decoded": compatible,
        "unique_weighted_optimum_certified": compatible and lower > loss,
        "decoded_loss": str(loss),
        "alternative_lower_bound": str(lower),
        "quartets": [
            {"taxa": quad, "resolution": decoded[quad],
             "scores": list(map(str, local[quad]))}
            for quad in sorted(decoded)
        ],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    try:
        print(json.dumps(infer(json.loads(args.input.read_text(), parse_float=str)), indent=2))
    except (OSError, ValueError, KeyError, TypeError, ZeroDivisionError) as error:
        parser.error(f"Invalid input ({error})")


if __name__ == "__main__":
    main()
