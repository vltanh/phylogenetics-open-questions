#!/usr/bin/env python3
"""Exact complete-fiber extraction for predetermined, score-filtered P-blocks.

This does not correct Multi-SpaM's adaptive partner search, removal, or RAxML gates.
The user must supply original don't-care columns and the actual seed-score offset.
All counting and acceptance decisions use Python integers. Branch fitting is optional.
"""
from __future__ import annotations

import argparse
from collections import defaultdict, deque
import json
import math
from pathlib import Path

BASES = "ACGT"
MATRIX = ((91, -114, -31, -123), (-114, 100, -125, -31),
          (-31, -125, 100, -114), (-123, -31, -114, 91))
SCORE = {(a, b): MATRIX[i][j] for i, a in enumerate(BASES) for j, b in enumerate(BASES)}
MINIMUM = -125


def validate_rows(rows):
    if len(rows) < 2 or len({len(row) for row in rows}) != 1:
        raise ValueError("Need at least two equally long rows.")
    if any(c not in BASES for row in rows for c in row):
        raise ValueError("Only oriented, unambiguous A/C/G/T don't-care columns are supported.")


def offset_matrix(n, offset):
    if isinstance(offset, int):
        return [[offset] * n for _ in range(n)]
    if len(offset) != n or any(len(row) != n for row in offset):
        raise ValueError("Offset must be an integer or a square matrix.")
    if any(not isinstance(v, int) for row in offset for v in row):
        raise ValueError("Score offsets must be integers.")
    if any(offset[a][b] != offset[b][a] for a in range(n) for b in range(n)):
        raise ValueError("Score offsets must be symmetric.")
    return [list(row) for row in offset]


def score_totals(rows, offset=0):
    validate_rows(rows)
    n = len(rows)
    totals = offset_matrix(n, offset)
    for a in range(n):
        for b in range(a + 1, n):
            totals[a][b] += sum(SCORE[x, y] for x, y in zip(rows[a], rows[b]))
            totals[b][a] = totals[a][b]
    return totals


def good_anchors(totals, threshold=1):
    return [a for a in range(len(totals))
            if all(a == b or totals[a][b] >= threshold for b in range(len(totals)))]


def adversarial_column(remainder, threshold):
    """Greedy maximal independent set of the failure graph gives a C/G witness."""
    n = len(remainder)
    bad = [[a != b and remainder[a][b] < threshold - MINIMUM
            for b in range(n)] for a in range(n)]
    if any(not any(row) for row in bad):
        raise ValueError("A complete fiber has no rejecting replacement.")
    independent = []
    for a in range(n):
        if all(not bad[a][b] for b in independent):
            independent.append(a)
    color = ["C" if a in independent else "G" for a in range(n)]
    assert all(any(bad[a][b] and color[a] != color[b] for b in range(n)) for a in range(n))
    return "".join(color)


def extract(rows, threshold=1, offset=0, certificates=False):
    """O(n²d) arithmetic operations; no enumeration of the 4^n site patterns."""
    if not isinstance(threshold, int):
        raise ValueError("Threshold must be integral.")
    totals = score_totals(rows, offset)
    accepted = bool(good_anchors(totals, threshold))
    kept, excluded = [], []
    n, d = len(rows), len(rows[0])
    for i in range(d):
        rest = [[totals[a][b] - SCORE[rows[a][i], rows[b][i]]
                 for b in range(n)] for a in range(n)]
        if good_anchors(rest, threshold - MINIMUM):
            kept.append(i)
        elif certificates:
            excluded.append({"position": i, "rejecting_column": adversarial_column(rest, threshold)})
    assert not kept or accepted
    return {"accepted": accepted, "positions": kept, "excluded": excluded,
            "rows": ["".join(row[i] for i in kept) for row in rows]}


def jc_distance(mismatches, total):
    if total <= 0:
        return None
    q = mismatches / total
    return -0.75 * math.log1p(-4 * q / 3) if q < 0.75 else None


def quartet_inverse(distances):
    """Known split 01|23; distance order 01,02,03,12,13,23. No clipping."""
    ab, ac, ad, bc, bd, cd = distances
    return [(ab + ac - bc) / 2, (ab + bc - ac) / 2,
            (cd + ac - ad) / 2, (cd + ad - ac) / 2,
            (ac + bd - ab - cd) / 2]


def fit_tree(edges, pair_records):
    """Known topology; standard weighted NNLS. Refuse unidentified edge systems."""
    import numpy as np
    from scipy.optimize import nnls
    adjacency = defaultdict(list)
    for k, edge in enumerate(edges):
        if len(edge) != 2 or edge[0] == edge[1]:
            raise ValueError("Each tree edge needs two distinct node labels.")
        a, b = edge
        adjacency[a].append((b, k))
        adjacency[b].append((a, k))
    if not edges or len(edges) != len(adjacency) - 1:
        raise ValueError("Edges must describe a nonempty tree.")
    seen = {next(iter(adjacency))}
    queue = deque(seen)
    while queue:
        for b, _ in adjacency[queue.popleft()]:
            if b not in seen:
                seen.add(b)
                queue.append(b)
    if len(seen) != len(adjacency):
        raise ValueError("Tree is disconnected.")
    matrix, target, weights = [], [], []
    for record in pair_records:
        if record["jc_distance"] is None:
            continue
        a, b = record["taxa"]
        if a not in adjacency or b not in adjacency or len(adjacency[a]) != 1 or len(adjacency[b]) != 1:
            raise ValueError("Observed taxa must be leaves of the supplied topology.")
        paths = {a: []}
        queue = deque([a])
        while queue and b not in paths:
            u = queue.popleft()
            for v, k in adjacency[u]:
                if v not in paths:
                    paths[v] = paths[u] + [k]
                    queue.append(v)
        row = [0.0] * len(edges)
        for k in paths[b]:
            row[k] = 1.0
        matrix.append(row)
        target.append(record["jc_distance"])
        weights.append(math.sqrt(record["retained_columns"]))
    if not matrix:
        raise ValueError("No finite pair distance is available.")
    design = np.asarray(matrix)
    rank = int(np.linalg.matrix_rank(design))
    if rank < len(edges):
        raise ValueError(f"Pair coverage identifies only rank {rank} of {len(edges)} edges.")
    w = np.asarray(weights)
    lengths, residual = nnls(design * w[:, None], np.asarray(target) * w)
    return {"edges": [{"nodes": e, "length": float(v)} for e, v in zip(edges, lengths)],
            "design_rank": rank, "weighted_residual_norm": float(residual),
            "weighting": "retained-column count; not an independence-based uncertainty estimate"}


def process(payload, certificates=False):
    if payload.get("selection_model") != "predetermined-score-only":
        raise ValueError("Input must declare selection_model='predetermined-score-only'. "
                         "Original adaptive Multi-SpaM output is not covered by this correction.")
    threshold, offset = payload.get("threshold", 1), payload.get("seed_score", 0)
    counts = defaultdict(lambda: [0, 0])
    extraction = []
    for block in payload["blocks"]:
        taxa, rows = block["taxa"], block["rows"]
        if len(taxa) != len(rows) or len(set(taxa)) != len(taxa):
            raise ValueError("A block needs one distinct taxon per row.")
        result = extract(rows, threshold, block.get("seed_score", offset), certificates)
        if not result["accepted"]:
            raise ValueError("An input block fails the declared original score gate.")
        extraction.append({"taxa": taxa, **result})
        for a in range(len(taxa)):
            for b in range(a + 1, len(taxa)):
                pair = tuple(sorted((taxa[a], taxa[b])))
                counts[pair][0] += sum(x != y for x, y in zip(result["rows"][a], result["rows"][b]))
                counts[pair][1] += len(result["positions"])
    pairs = [{"taxa": pair, "mismatches": m, "retained_columns": n,
              "mismatch_fraction": m / n if n else None, "jc_distance": jc_distance(m, n)}
             for pair, (m, n) in sorted(counts.items())]
    answer = {"selection_model": payload["selection_model"], "threshold": threshold,
              "blocks": extraction, "pairs": pairs,
              "scope": "Homologous iid columns; fixed candidates; score-only ascertainment. "
                       "Finite-sample distance ratios are estimates, not exactly unbiased estimators."}
    if "tree_edges" in payload:
        answer["branch_fit"] = fit_tree(payload["tree_edges"], pairs)
    return answer


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--certificates", action="store_true")
    args = parser.parse_args()
    result = process(json.loads(args.input.read_text()), args.certificates)
    output = json.dumps(result, indent=2, ensure_ascii=False) + "\n"
    if args.output:
        args.output.write_text(output)
    else:
        print(output, end="")


if __name__ == "__main__":
    main()
