#!/usr/bin/env python3
"""Independent exact comparison against all labelled graphs for n <= 5."""

from itertools import combinations, product
import importlib.util
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("cograph_sandwich",
                                            ROOT / "tools/cograph_sandwich.py")
module = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = module
spec.loader.exec_module(module)


def brute_cograph(n, mask, pairs):
    edges = {pairs[i] for i in range(len(pairs)) if mask >> i & 1}
    for vertices in combinations(range(n), 4):
        degree = [sum(tuple(sorted((v, w))) in edges for w in vertices if w != v)
                  for v in vertices]
        if sorted(degree) == [1, 1, 2, 2]:
            return False
    return True


def edges_of(mask, pairs):
    return frozenset(pairs[i] for i in range(len(pairs)) if mask >> i & 1)


def mask_of(edges, pair_index):
    return sum(1 << pair_index[tuple(e)] for e in edges)


def main():
    by_n = []
    for n in range(6):
        pairs = list(combinations(range(n), 2))
        index = {e: i for i, e in enumerate(pairs)}
        cographs = sorted((h for h in range(1 << len(pairs))
                           if brute_cograph(n, h, pairs)), key=int.bit_count)
        total = 0
        counts = {"infeasible": 0, "unique_minimal": 0, "multiple_minimal": 0}
        for state in product(range(3), repeat=len(pairs)):
            # 0 forbidden, 1 optional, 2 required.
            lo = sum(1 << i for i, x in enumerate(state) if x == 2)
            hi = sum(1 << i for i, x in enumerate(state) if x != 0)
            feasible = [h for h in cographs if h & lo == lo and h & ~hi == 0]
            lower, upper = edges_of(lo, pairs), edges_of(hi, pairs)
            candidate = module.completion(n, lower, upper)
            assert (candidate is not None) == bool(feasible), (n, lo, hi)
            if candidate is not None:
                cm = mask_of(candidate, index)
                assert cm in feasible
            output = module.classify(n, lower, upper)
            q = len(upper - lower)
            assert output["oracle_calls"] <= 3 * q + 1
            minimal = []
            for h in feasible:
                if not any(k & h == k for k in minimal):
                    minimal.append(h)
            expected = "infeasible" if not feasible else (
                "unique_minimal" if len(minimal) == 1 else "multiple_minimal")
            assert output["status"] == expected, (n, lo, hi, output, minimal)
            counts[expected] += 1
            if feasible:
                core = hi
                for h in feasible:
                    core &= h
                assert mask_of(output["core"], index) == core
                if expected == "unique_minimal":
                    assert mask_of(output["minimal"], index) == minimal[0]
                    assert output["oracle_calls"] == q + 1
                else:
                    a = mask_of(output["first_minimal"], index)
                    b = mask_of(output["second_minimal"], index)
                    assert a in minimal and b in minimal and a != b
                    assert a & b != a and a & b != b
            total += 1
        by_n.append({"vertices": n, "cographs": len(cographs),
                     "sandwiches": total, **counts})
        print(json.dumps(by_n[-1]), flush=True)

    c4 = frozenset({(0, 2), (0, 3), (1, 2), (1, 3)})
    assert module.is_cograph(4, c4)
    assert all(not module.is_cograph(4, c4 - {e}) for e in c4)
    assert module.classify(4, frozenset(), c4)["minimal"] == []
    report = {"method": "all 3-state edge assignments through five vertices",
              "results": by_n, "direct_edge_deletion_trap": "passed",
              "lean_compiled": False}
    (ROOT / "checks/results.json").write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
