#!/usr/bin/env python3
"""Compare the band solver with independent full-dimensional optimization."""
from functools import lru_cache
from itertools import combinations_with_replacement, product
from pathlib import Path
import importlib.util
import json

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("solver", ROOT / "solver.py")
solver = importlib.util.module_from_spec(spec)
spec.loader.exec_module(solver)


def exhaustive_optimum(words):
    words = tuple(words)
    lengths = tuple(map(len, words))
    m = len(words)

    @lru_cache(None)
    def dp(state):
        if state == lengths:
            return 0
        best = float("inf")
        for mask in range(1, 1 << m):
            selected = [i for i in range(m) if mask >> i & 1]
            if any(state[i] == lengths[i] for i in selected):
                continue
            col = [None] * m
            nxt = list(state)
            for i in selected:
                col[i] = words[i][state[i]]
                nxt[i] += 1
            local = sum(col[i] != col[j] for i in range(m) for j in range(i + 1, m))
            best = min(best, local + dp(tuple(nxt)))
        return best
    return dp((0,) * m)


def main():
    alphabet = [()] + [p for k in (1, 2) for p in product("01", repeat=k)]
    instances = decisions = 0
    for m in range(2, 6):
        for words in combinations_with_replacement(alphabet, m):
            opt = exhaustive_optimum(words)
            instances += 1
            for budget in sorted({0, max(0, opt-1), opt, opt+1, opt+m}):
                result = solver.solve(words, budget)
                decisions += 1
                assert (result is not None) == (opt <= budget), (words, budget, opt, result)
                if result is not None:
                    rows = result["alignment"]
                    assert [tuple(x for x in r if x is not None) for r in rows] == list(words)
                    assert solver.score(rows) == result["cost"] == opt
                    assert not rows or all(any(r[j] is not None for r in rows)
                                           for j in range(len(rows[0])))
    # Arbitrarily large multiplicities are a genuine parameter compression.
    for multiplicity in (2, 3, 20, 1000):
        words = ["AC"] * multiplicity + ["AG"]
        result = solver.solve(words, multiplicity)
        assert result["cost"] == multiplicity
        assert result["band"] == 1 and result["classes"] == 2
    result = {"original_uncompressed_instances": instances,
              "budget_decisions": decisions, "multiplicity_examples": 4}
    print(json.dumps(result, indent=2))
    (ROOT / "checks" / "verification.json").write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
