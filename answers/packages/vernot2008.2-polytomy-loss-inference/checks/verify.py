#!/usr/bin/env python3
"""Independent source-recurrence, optimal-history, and wrapper checks."""
from functools import lru_cache
from itertools import product
import json
from pathlib import Path
import random
from solve import PCC, join, parse_component, one_history, all_histories, reconcile


def subsets(x):
    s = x
    while True:
        yield s
        if not s:
            return
        s = (s - 1) & x


@lru_cache(None)
def support(t):
    return 1 << t if isinstance(t, int) else support(t[0]) | support(t[1])


@lru_cache(None)
def original_cost(t, incoming):
    """Direct published min-over-subsets recurrence, with no summaries."""
    if isinstance(t, int):
        return int(incoming != 0)
    left, right = t
    n = support(t)
    nl, nr = support(left), support(right)
    if nl & nr:
        return min(int(kept != incoming) + original_cost(left, (kept | n) & ~nl)
                   + original_cost(right, (kept | n) & ~nr) for kept in subsets(incoming))
    return min(int(kept != incoming) + original_cost(left, to_left)
               + original_cost(right, kept & ~to_left)
               for kept in subsets(incoming) for to_left in subsets(kept))


@lru_cache(None)
def original_histories(t, incoming):
    """Direct optimum-edge-placement sets, including source-route choices."""
    if isinstance(t, int):
        return frozenset({(("", incoming),) if incoming else ()})
    left, right = t
    n, nl, nr = support(t), support(left), support(right)
    best = original_cost(t, incoming)
    result = set()
    for kept in subsets(incoming):
        choices = [((kept | n) & ~nl, (kept | n) & ~nr)] if nl & nr else [
            (to_left, kept & ~to_left) for to_left in subsets(kept)]
        for fl, fr in choices:
            if int(kept != incoming) + original_cost(left, fl) + original_cost(right, fr) != best:
                continue
            own = (("", incoming & ~kept),) if kept != incoming else ()
            for a in original_histories(left, fl):
                for b in original_histories(right, fr):
                    result.add(own + tuple(("/0" + e, f) for e, f in a)
                               + tuple(("/1" + e, f) for e, f in b))
    return frozenset(result)


@lru_cache(None)
def shapes(n):
    if n == 1:
        return (None,)
    return tuple((a, b) for k in range(1, n) for a in shapes(k) for b in shapes(n-k))


def label(shape, labels):
    it = iter(labels)
    def go(s):
        return next(it) if s is None else (go(s[0]), go(s[1]))
    return go(shape)


def json_tree(t):
    return str(t) if isinstance(t, int) else [json_tree(t[0]), json_tree(t[1])]


def main():
    checked = 0
    enumerated_states = 0
    enumerated_outputs = 0
    for k in range(1, 5):
        alphabet = list(map(str, range(k)))
        universe = (1 << k) - 1
        for n in range(1, 6):
            for shape in shapes(n):
                for labels in product(range(k), repeat=n):
                    t = label(shape, labels)
                    node = parse_component(json_tree(t), alphabet)
                    edge_paths = {}
                    pending = [(node, "")]
                    while pending:
                        current, path = pending.pop()
                        edge_paths[current.edge] = path
                        if current.kind != "leaf":
                            pending.extend([(current.right, path + "/1"), (current.left, path + "/0")])
                    for incoming in subsets(universe & ~support(t)):
                        exact = original_cost(t, incoming)
                        assert node.value(incoming) == exact, (t, incoming, exact)
                        assert len(one_history(node, incoming)) == exact
                        checked += 1
                        if k <= 3 and n <= 4:
                            got = list(all_histories(node, incoming))
                            normalized = [tuple((edge_paths[e], f) for e, f in h) for h in got]
                            assert len(set(normalized)) == len(normalized), ("duplicate", t, incoming)
                            assert set(normalized) == original_histories(t, incoming), (t, incoming)
                            enumerated_states += 1
                            enumerated_outputs += len(got)
    rng = random.Random(2008)
    def random_tree(n, k):
        if n == 1:
            return rng.randrange(k)
        split = rng.randrange(1, n)
        return random_tree(split, k), random_tree(n-split, k)
    for k in range(2, 9):
        alphabet = list(map(str, range(k)))
        universe = (1 << k) - 1
        for _ in range(500):
            t = random_tree(rng.randrange(2, 20), k)
            node = parse_component(json_tree(t), alphabet)
            for incoming in subsets(universe & ~support(t)):
                exact = original_cost(t, incoming)
                assert node.value(incoming) == exact
                assert len(one_history(node, incoming)) == exact
                checked += 1
    wrapper_cases = [
        (["A", "B"], ["A", "B"], 0, 0),
        (["A", "B"], ["A", "A"], 0, 1),
        (["A", "B", "C"], ["A", "B"], 1, 0),
        (["A", ["B", "C", "D"], "E"], ["A", ["B", "C"]], 2, 0),
        (["A", ["B", "C", ["D", "E", "F"]]], ["A", "D"], 2, 0),
        (["X", ["A", "B", "C"]], ["A", "B"], 1, 0),
        (["X", ["A", "B", "C"]], "A", 0, 0),
    ]
    for s, g, losses, dups in wrapper_cases:
        got = reconcile(s, g)
        assert got["minimum_combined_losses"] == losses, (s, g, got)
        assert got["required_duplications"] == dups, (s, g, got)
    example = json.loads((Path(__file__).parent / "example_trees.json").read_text())
    got = reconcile(example["species"], example["gene"])
    assert got["minimum_combined_losses"] == 6
    assert got["components"][0]["minimum"] == 2
    # An unbounded-degree example with a nontrivial mandatory-loss interaction.
    alphabet = [f"s{i}" for i in range(10000)]
    large = parse_component([["s0", "s2"], ["s1", "s2"]], alphabet)
    incoming = large.universe & ~large.support
    assert large.value(incoming) == 2
    assert len(one_history(large, incoming)) == 2
    # Caterpillar regression: many charged edges, no recursive tuple copying or
    # call-stack traversal; also exercise the complete iterator's first output.
    chain_size = 2000
    chain = PCC(0, 1, 7)
    gene_chain = "A"
    for i in range(1, chain_size + 1):
        chain = join(chain, PCC(2 * i - 1, 2, 7), 2 * i)
        gene_chain = [gene_chain, "B"]
    assert chain.value(4) == chain_size
    assert len(one_history(chain, 4)) == chain_size
    assert len(next(all_histories(chain, 4))) == chain_size
    chain_full = reconcile(["A", "B", "C"], gene_chain)
    assert chain_full["minimum_combined_losses"] == chain_size
    assert chain_full["required_duplications"] == chain_size - 1
    receipt = {
        "source_recurrence_states": checked,
        "complete_history_states": enumerated_states,
        "complete_optimal_outputs": enumerated_outputs,
        "full_tree_wrapper_cases": len(wrapper_cases) + 1,
        "unbounded_degree_example": 10000,
        "caterpillar_regression_nodes": 2 * chain_size + 1,
        "result": "PASS",
        "lean_compilation": "not run",
    }
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
