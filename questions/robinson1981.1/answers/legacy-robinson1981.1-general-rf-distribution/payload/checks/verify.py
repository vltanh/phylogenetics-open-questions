#!/usr/bin/env python3
"""Independent split-family checks; these do not establish unbounded correctness."""

from __future__ import annotations

import itertools
import json
from pathlib import Path
import sys
from time import perf_counter

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from general_rf import (add, compatible, core, distribution_from_splits, mul,
                        shift, split_input, star_polynomials)


def families(n: int) -> list[frozenset[int]]:
    """Enumerate every compatible nontrivial split family, independently of DP."""
    available = [s << 1 for s in range(1, 1 << (n - 1)) if 2 <= s.bit_count() <= n - 2]
    result: list[frozenset[int]] = []

    def visit(chosen: list[int], candidates: list[int]) -> None:
        result.append(frozenset(chosen))
        for i, s in enumerate(candidates):
            visit(chosen + [s], [t for t in candidates[i + 1 :] if compatible(s, t)])

    visit([], available)
    return result


def histogram(reference: frozenset[int], targets: list[frozenset[int]]) -> list[int]:
    h = [0]
    for t in targets:
        d = len(reference ^ t)
        if d >= len(h):
            h.extend([0] * (d + 1 - len(h)))
        h[d] += 1
    return h


def cut_sum(n: int, reference: frozenset[int]) -> list[int]:
    """Exponential union-find implementation of the contraction/cut formula."""
    weights, edges = core(n, set(reference))
    q = star_polynomials(n)
    result = [0]
    for mask in range(1 << len(edges)):
        parent = list(range(len(weights)))

        def find(i: int) -> int:
            while parent[i] != i:
                i = parent[i]
            return i

        cuts = 0
        for i, (u, v) in enumerate(edges):
            if mask >> i & 1:
                cuts += 1
            else:
                parent[find(u)] = find(v)
        components: dict[int, int] = {}
        for v, w in enumerate(weights):
            components[find(v)] = components.get(find(v), 0) + w
        term = [1]
        for w in components.values():
            term = mul(term, q[w + 2])
        for _ in range(cuts):
            term = mul(term, [1, 0, -1])
        result = add(result, shift(term, len(edges) - cuts))
    return result


def main() -> None:
    report = {"ordinary_all_reference_checks": [], "general_direct_checks": [],
              "three_way_checks": 0, "benchmarks": []}
    for n in range(3, 8):
        ff = families(n)
        # All references through six taxa; stratified references at seven taxa.
        refs = ff if n <= 6 else ff[::53] + [ff[-1]]
        for ref in refs:
            expected = histogram(ref, ff)
            observed = distribution_from_splits(n, set(ref), general=False)
            assert observed == expected, (n, ref, expected, observed)
            assert cut_sum(n, ref) == expected
            report["three_way_checks"] += 1
        assert len(ff) == sum(star_polynomials(n)[n])
        report["ordinary_all_reference_checks"].append(
            {"n": n, "ordinary_trees": len(ff), "references": len(refs),
             "pair_distances": len(refs) * len(ff)})
        if n <= 6:
            trivial = [1 << i for i in range(1, n)] + [(1 << n) - 2]
            full = [f | frozenset(trivial[i] for i in range(n) if mask >> i & 1)
                    for f in ff for mask in range(1 << n)]
            # All reference trees through five taxa, then twelve six-taxon
            # references across all degrees and pendant-label assignments.
            refs_full = full if n <= 5 else full[:: max(1, len(full) // 12)][:12]
            for ref in refs_full:
                expected = histogram(ref, full)
                observed = distribution_from_splits(n, set(ref) - set(trivial))
                assert observed == expected, (n, ref)
            report["general_direct_checks"].append(
                {"n": n, "general_trees": len(full), "references": len(refs_full),
                 "pair_distances": len(refs_full) * len(full)})
    assert distribution_from_splits(2, set()) == [1, 1]
    data = json.loads((ROOT / "examples/internal_labels.json").read_text())
    n, nontrivial, full = split_input(data)
    expected = [1, 9, 39, 107, 195, 231, 169, 69, 12]
    assert distribution_from_splits(n, nontrivial) == expected
    report["internal_label_example"] = {"reference_edges": len(full), "counts": expected,
                                         "total": sum(expected)}
    for n in (20, 40, 80):
        ref = {((1 << k) - 1) << 1 for k in range(2, n - 1)}
        start = perf_counter()
        result = distribution_from_splits(n, ref)
        elapsed = perf_counter() - start
        assert sum(result) == 2**n * sum(star_polynomials(n)[n])
        report["benchmarks"].append({"shape": "binary caterpillar", "n": n,
                                      "seconds": round(elapsed, 6),
                                      "coefficients": len(result),
                                      "largest_coefficient_digits": len(str(max(result)))})
    output = ROOT / "checks/results.json"
    output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
