"""Independent all-pairs BioNJ and native patristic-distance checks."""

from fractions import Fraction as Q
from itertools import combinations
from math import isclose
from pathlib import Path
from random import Random
from subprocess import run
from tempfile import TemporaryDirectory
import re
import sys

from ninja_bionj import bionj


WITNESS = (
    (0, 36, 24, 21, 31, 27),
    (36, 0, 34, 29, 22, 40),
    (24, 34, 0, 40, 37, 33),
    (21, 29, 40, 0, 35, 38),
    (31, 22, 37, 35, 0, 32),
    (27, 40, 33, 38, 32, 0),
)


def full_bionj(source, prescribed=()):
    n = len(source)
    active = set(range(n))
    dist = {(i, j): Q(source[i][j]) for i in active for j in active}
    variance = dist.copy()
    edges = []
    trace = []
    while len(active) > 3:
        m = len(active)
        rs = {i: sum(dist[i, j] for j in active) for i in active}
        q = {(i, j): (m - 2) * dist[i, j] - rs[i] - rs[j]
             for i, j in combinations(sorted(active), 2)}
        a, b = prescribed[len(trace)] if len(trace) < len(prescribed) else min(
            q, key=lambda pair: (q[pair], pair))
        rest = active - {a, b}
        var = variance[a, b]
        covariance = {k: (variance[a, k] + variance[b, k] - var) / 2 for k in rest}
        slope = sum(variance[a, k] - covariance[k] for k in rest)
        slope_complement = sum(variance[b, k] - covariance[k] for k in rest)
        raw = slope_complement / (slope + slope_complement) if var else Q(1, 2)
        weight = max(Q(0), min(Q(1), raw))
        ell_a = (dist[a, b] + (rs[a] - rs[b]) / (m - 2)) / 2
        ell_b = dist[a, b] - ell_a
        parent = n + len(trace)
        trace.append((a, b, q[a, b], weight))
        edges.extend(((parent, a, ell_a), (parent, b, ell_b)))
        active = rest | {parent}
        for k in rest:
            dist[k, parent] = dist[parent, k] = (
                weight * dist[a, k] + (1 - weight) * dist[b, k]
                - weight * ell_a - (1 - weight) * ell_b
            )
            variance[k, parent] = variance[parent, k] = (
                weight ** 2 * variance[a, k] + (1 - weight) ** 2 * variance[b, k]
                + 2 * weight * (1 - weight) * covariance[k]
            )
        dist[parent, parent] = variance[parent, parent] = Q(0)
    parent = n + len(trace)
    for a in sorted(active):
        b, c = active - {a}
        edges.append((parent, a, (dist[a, b] + dist[a, c] - dist[b, c]) / 2))
    return edges, trace


def verify_exact():
    rng = Random(1765)
    cases = [WITNESS, tuple((0,) * 5 for _ in range(5))]
    for n in range(4, 11):
        for denominator in (1, 2, 7):
            matrix = [[0] * n for _ in range(n)]
            for a, b in combinations(range(n), 2):
                matrix[a][b] = matrix[b][a] = Q(rng.randint(10, 20), denominator)
            cases.append(matrix)
    for matrix in cases:
        edges, trace = full_bionj(matrix)
        native_model_edges, native_model_trace, _ = bionj(matrix)
        assert trace == native_model_trace
        assert sorted(edges) == sorted(native_model_edges)
    assert full_bionj(WITNESS)[1][:2] == [
        (1, 4, -230, Q(21, 44)), (0, 3, Q(-6669, 44), Q(355, 504))
    ]


def leaf_distances(edges, n):
    neighbors = {}
    for a, b, length in edges:
        neighbors.setdefault(a, []).append((b, length))
        neighbors.setdefault(b, []).append((a, length))
    distances = {}
    for start in range(n):
        queue = [(start, start, 0)]
        for node, parent, length in queue:
            if start < node < n:
                distances[start, node] = length
            queue.extend((neighbor, node, length + edge) for neighbor, edge in neighbors[node]
                         if neighbor != parent)
    return distances


def parse_newick(tree, n):
    tokens = re.findall(r"t\d+|[(),:;]|[-+]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][-+]?\d+)?", tree)
    edges = []
    next_node = n
    offset = 0

    def parse(parent):
        nonlocal next_node, offset
        token = tokens[offset]
        offset += 1
        if token == "(":
            actual = next_node
            next_node += 1
            while True:
                parse(actual)
                punctuation = tokens[offset]
                offset += 1
                if punctuation == ")":
                    break
                assert punctuation == ","
        else:
            actual = int(token[1:])
        if parent is not None:
            assert tokens[offset] == ":"
            edges.append((actual, parent, float(tokens[offset + 1])))
            offset += 2

    parse(None)
    assert tokens[offset:] == [";"]
    return edges


def verify_native(binary, base, scratch):
    binary, base = Path(binary).resolve(), Path(base).resolve()
    with TemporaryDirectory(prefix="independent-bionj-", dir=Path(scratch).resolve()) as temp:
        temp = Path(temp)
        path = temp / "matrix.phy"
        n = len(WITNESS)
        data = str(n) + "\n" + "".join(
            f"t{i} " + " ".join(map(str, row)) + "\n" for i, row in enumerate(WITNESS))
        path.write_text(data)
        common = ["--in_type", "d", "--memory", "0.11", "--tmp_dir", temp, "--verbose", "3", path]
        parsed = run([binary, "--bionj", *common], capture_output=True, text=True, check=True)
        observed = [tuple(sorted(map(int, match))) for match in re.findall(
            r"join \d+: (\d+) \(\d+\) \+ (\d+) \(\d+\)", parsed.stderr)]
        predicted, trace = full_bionj(WITNESS, observed[:n - 3])
        assert observed[:2] == [(a, b) for a, b, _, _ in full_bionj(WITNESS)[1][:2]]
        assert len(trace) == n - 3
        actual = leaf_distances(parse_newick(parsed.stdout, n), n)
        expected = leaf_distances(predicted, n)
        assert actual.keys() == expected.keys()
        assert all(isclose(actual[pair], expected[pair], rel_tol=0, abs_tol=Q(4, 100000))
                   for pair in actual)
        for method in ("auto", "extmem"):
            cmd = ["--method", method, *common]
            prior = run([base, *cmd], capture_output=True, text=True, check=True)
            default = run([binary, *cmd], capture_output=True, text=True, check=True)
            assert default.stdout == prior.stdout


if __name__ == "__main__":
    verify_exact()
    if len(sys.argv) == 4:
        verify_native(*sys.argv[1:])
    print("Independent covariance recurrence, exact weighted trees and requested native checks passed")
