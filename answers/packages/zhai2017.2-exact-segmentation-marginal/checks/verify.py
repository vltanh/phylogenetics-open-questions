#!/usr/bin/env python3
"""Independent exact enumeration of raw and canonical latent segmentations."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import importlib.util
import json
import math

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("geopip_marginal", ROOT / "src/geopip_marginal.py")
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)


def compositions(n):
    if n == 0:
        yield []
    else:
        for first in range(1, n + 1):
            for tail in compositions(n - first):
                yield [first] + tail


def weak_compositions(n, k):
    if k == 0:
        if n == 0:
            yield []
    else:
        for first in range(n + 1):
            for tail in weak_compositions(n - first, k - 1):
                yield [first] + tail


def encode(raw):
    positive, runs = [], [0]
    for length in raw:
        if length:
            positive.append(length)
            runs.append(0)
        else:
            runs[-1] += 1
    return positive, runs


def decode(positive, runs):
    out = [0] * runs[0]
    for length, r in zip(positive, runs[1:]):
        out += [length] + [0] * r
    return out


def skeleton_enumeration(rho, empty, b):
    n = len(b) - 1
    s = (1 - rho) * empty
    c = 1 / (1 - s)
    total = Q(0)
    moment = Q(0)
    boundary = [Q(0)] * max(0, n - 1)
    segments = {(i, j): Q(0) for i in range(n) for j in range(i + 1, n + 1)}
    for lengths in compositions(n):
        k = len(lengths)
        mass = rho * (1 - rho)**(k - 1) * c**(k + 1)
        position = 0
        edges = []
        for length in lengths:
            edge = position, position + length
            mass *= b[edge[0]][edge[1]]
            edges.append(edge)
            position += length
        total += mass
        moment += k * mass
        for i, j in edges:
            segments[i, j] += mass
            if j < n:
                boundary[j - 1] += mass
    return total, moment, boundary, segments


def raw_truncation(rho, empty, b, maximum):
    n = len(b) - 1
    total = Q(0)
    for k in range(1, maximum + 1):
        for lengths in weak_compositions(n, k):
            mass = rho * (1 - rho)**(k - 1)
            position = 0
            for length in lengths:
                mass *= b[position][position + length] if length else empty
                position += length
            total += mass
    return total


def valid_block_table(word):
    # A proper iid-category block law: geometric block length, then iid letters.
    cats = [(Q(2, 5), Q(1, 3), Q(2, 3)), (Q(3, 5), Q(2, 3), Q(1, 4))]
    n = len(word)
    e = sum(w * (1 - length) for w, length, _ in cats)
    b = [[Q(0)] * (n + 1) for _ in range(n + 1)]
    for i in range(n):
        for j in range(i + 1, n + 1):
            for weight, length, prob_a in cats:
                mass = weight * (1 - length) * length**(j - i)
                for char in word[i:j]:
                    mass *= prob_a if char == "A" else 1 - prob_a
                b[i][j] += mass
    return e, b


def main():
    counts = {"codec_histories": 0, "finite_models": 0, "raw_series_checks": 0,
              "log_pip_checks": 0, "posterior_segment_comparisons": 0}
    for size in range(7):
        for raw in product(range(4), repeat=size):
            positive, runs = encode(raw)
            assert decode(positive, runs) == list(raw)
            assert sum(positive) == sum(raw)
            assert len(runs) == len(positive) + 1
            counts["codec_histories"] += 1
    for n in range(1, 8):
        for rho in [Q(1, 7), Q(1, 2), Q(1)]:
            for empty in [Q(0), Q(1, 3), Q(1)]:
                b = [[Q(0)] * (n + 1) for _ in range(n + 1)]
                for i in range(n):
                    for j in range(i + 1, n + 1):
                        b[i][j] = Q((i * 7 + j * 11 + n) % 13, 17 * (j - i))
                out = mod.table_marginal(rho, empty, b)
                total, moment, boundary, segments = skeleton_enumeration(rho, empty, b)
                assert out["likelihood"] == total
                if total:
                    ek = moment / total
                    assert out["expected_visible_blocks"] == ek
                    assert out["expected_total_blocks"] == (ek + (1 - rho) * empty) / (1 - (1 - rho) * empty)
                    assert out["boundary_probabilities"] == [a / total for a in boundary]
                    assert 1 + sum(out["boundary_probabilities"]) == ek
                    for entry in out["segment_probabilities"]:
                        assert entry["probability"] == segments[entry["start"], entry["end"]] / total
                        counts["posterior_segment_comparisons"] += 1
                else:
                    assert out["expected_visible_blocks"] is None
                counts["finite_models"] += 1
    for n in range(5):
        for chars in product("AB", repeat=n):
            empty, b = valid_block_table("".join(chars))
            for rho in [Q(1, 3), Q(1)]:
                exact = mod.table_marginal(rho, empty, b)["likelihood"]
                previous = Q(0)
                for maximum in [1, 2, 4, 8]:
                    truncated = raw_truncation(rho, empty, b, maximum)
                    assert previous <= truncated <= exact
                    assert exact - truncated <= (1 - rho)**maximum
                    previous = truncated
                    counts["raw_series_checks"] += 1
    for rho in [Q(1, 3), Q(1)]:
        for empty in [Q(0), Q(1, 3), Q(1)]:
            out = mod.table_marginal(rho, empty, [[Q(0)]])
            assert out["likelihood"] == rho * empty / (1 - (1 - rho) * empty)
            if empty:
                assert out["expected_total_blocks"] == 1 / (1 - (1 - rho) * empty)
    # A normalized law with e=1 has no nonempty blocks.
    out = mod.table_marginal(Q(1, 10), Q(1), [[0, 0], [0, 0]])
    assert out["likelihood"] == 0 and out["expected_total_blocks"] is None
    # Independently enumerate finite skeletons for the actual PIP block formula.
    for n in range(7):
        for rho in [0.12, 0.7, 1.0]:
            categories = [
                {"weight": 0.4, "nu": 1.7, "empty_column_probability": 0.2,
                 "column_probabilities": [0.13 + (j % 3) * 0.07 for j in range(n)]},
                {"weight": 0.6, "nu": 4.1, "empty_column_probability": 0.1,
                 "column_probabilities": [0.19 + (j % 2) * 0.03 for j in range(n)]},
            ]
            out = mod.pip_log_marginal(rho, categories)
            empty = sum(c["weight"] * math.exp(c["nu"] * (c["empty_column_probability"] - 1))
                        for c in categories)
            if n == 0:
                likelihood = rho * empty / (1 - (1 - rho) * empty)
                assert math.isclose(math.exp(out["log_likelihood"]), likelihood, rel_tol=1e-12)
            else:
                b = [[0.0] * (n + 1) for _ in range(n + 1)]
                for i in range(n):
                    for j in range(i + 1, n + 1):
                        length = j - i
                        for cat in categories:
                            b[i][j] += (cat["weight"] * math.exp(cat["nu"] * (cat["empty_column_probability"] - 1))
                                        * cat["nu"]**length / math.factorial(length)
                                        * math.prod(cat["column_probabilities"][i:j]))
                total, moment, _, _ = skeleton_enumeration(rho, empty, b)
                assert math.isclose(math.exp(out["log_likelihood"]), total, rel_tol=1e-11)
                assert math.isclose(out["expected_visible_blocks"], moment / total, rel_tol=1e-11)
            counts["log_pip_checks"] += 1
    print(json.dumps({"status": "passed", **counts}, indent=2))


if __name__ == "__main__":
    main()
