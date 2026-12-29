"""Cross-check coloring with exhaustive membership completions."""

from itertools import product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "code"))
from conflicts import solve_partial
from verifier import parse_graph, verify


def costs(signatures):
    groups = [{s} for s in set(signatures) if len(s) > 1]
    total = len(groups)
    peak = 0
    while groups:
        seen = groups.pop()
        changed = True
        while changed:
            changed = False
            for group in groups[:]:
                if any(x & y for x in group for y in seen):
                    seen.update(group)
                    groups.remove(group)
                    changed = True
        peak = max(peak, len(seen))
    return total, peak


def possibilities(rows, required, excluded):
    choices = []
    for x, must in required.items():
        free = set(rows) - set(must) - set(excluded[x])
        choices.append([frozenset(must) | {i for i, keep in zip(free, bits) if keep}
                        for bits in product((0, 1), repeat=len(free))])
    return {costs(m) for m in product(*choices)}


def check(rows, required, excluded):
    feasible = possibilities(rows, required, excluded)
    for block in (False, True):
        result = solve_partial(rows, required, excluded, per_block=block)
        cost = verify(*parse_graph(result), network=True)
        assert cost in feasible
        assert cost[block] == result["optimum"] == min(t[block] for t in feasible)
        assert cost == (result["hybrid_vertices"], result["maximum_block_hybrids"])
    return feasible


def main():
    for r, n in [(0, 2), (2, 0), (1, 3), (2, 3), (3, 2)]:
        rows = [str(i) for i in range(r)]
        for m in product((0, 1, 2), repeat=n*r):
            def cols(v):
                return {str(x): [i for j, i in enumerate(rows) if m[x*r+j] == v]
                        for x in range(n)}
            check(rows, cols(1), cols(2))
    try:
        solve_partial(["a"], {"x": ["a"]}, {"x": ["a"]})
    except ValueError:
        pass
    else:
        raise AssertionError("Inconsistent prescription accepted")
    spec = json.loads((ROOT / "examples/conflicting-objectives.json").read_text())
    feasible = check(**spec)
    assert (3, 3) in feasible and (4, 2) in feasible and (3, 2) not in feasible
    assert all(t >= 3 and b >= 2 for t, b in feasible)
    print("PASS partial antichain colorings, network witnesses and incompatible minima")


if __name__ == "__main__":
    main()
