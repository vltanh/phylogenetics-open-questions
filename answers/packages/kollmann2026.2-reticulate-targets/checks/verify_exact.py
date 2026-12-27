"""Independent checks of arbitrary-level targets and budget minimization."""

from functools import cache
from itertools import combinations, permutations, product
from math import inf
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from exact import exact_cover, reductions, targets, tcs_survival_obstruction
from full import full_value, stuck_display
from level_one import Gall, to_network
from network import Network, arcs
from oracle import apply, min_reductions
from verify import is_tcs


def subgraphs(net):
    """Normalize every rooted subgraph with allowed leaves."""
    result = set()
    for k in range(len(net.arcs) + 1):
        for keep in combinations(net.arcs, k):
            candidate = Network(net.root, frozenset(keep))
            reached = candidate.descendants(net.root) | {net.root}
            if reached == set(candidate.children) and candidate.leaves <= net.leaves:
                t = candidate.suppress()
                t.check_binary()
                result.add(t)
    return result


def brute_cover(net, family, tree_child, survival, query, answer):
    rows = tuple(moves for moves in min_reductions(net) if not tree_child or is_tcs(moves))
    assert set(rows) == {moves for moves, _ in reductions(net, tree_child=tree_child)}

    @cache
    def hits(moves):
        w = apply(net, moves).root
        return frozenset(t for t in query if not (r := apply(t, moves)).arcs
                         and (not survival or r.root == w))

    if answer.rows is None:
        assert answer.missing in query and all(answer.missing not in hits(s) for s in rows)
        return
    assert answer.missing is None
    assert set(answer.rows) <= set(rows)
    assert frozenset().union(*(hits(s) for s in answer.rows)) == query
    for k in range(answer.minimum):
        assert all(frozenset().union(*(hits(s) for s in f)) != query
                   for f in combinations(rows, k)), (net, family, tree_child, survival)


def verify(net):
    net.check_binary()
    part = subgraphs(net)
    outcomes = {}
    for family in ("all", "orchard", "tree_child"):
        query = {t for t in part if family == "all" or
                 (family == "orchard" and min_reductions(t)) or
                 (family == "tree_child" and t.tree_child)}
        assert query == set(targets(net, family))
        for tc, s in product((False, True), repeat=2):
            result = exact_cover(net, family=family, tree_child=tc, survival=s)
            brute_cover(net, family, tc, s, query, result)
            outcomes[family, tc, s] = result.minimum
            if family == "all":
                assert full_value(net, survival=s, tree_child=tc) == (
                    inf if result.minimum is None else result.minimum)
            if tc and s:
                assert (result.minimum is None) == bool(net.reticulations)
                if not net.reticulations:
                    assert result.minimum == outcomes[family, False, True]
    return outcomes


def insert_hybrid(net, x, y, idx):
    """The reverse of a reticulated cherry reduction on distinct leaves."""
    a, = net.parents[x]
    b, = net.parents[y]
    r, p = f"r{idx}", f"p{idx}"
    base = net.arcs - {(a, x), (b, y)}
    return Network(net.root, base | {(a, r), (b, p), (p, r), (p, y), (r, x)})


def test_locks():
    tree = to_network(("x", ("y", "z")))
    for schedule in product(permutations(("x", "y", "z"), 2), repeat=3):
        net = tree
        for idx, (x, y) in enumerate(schedule):
            net = insert_hybrid(net, x, y, idx)
        # Put an ordinary cherry below the last hybrid to test the bridge case.
        x = schedule[-1][0]
        extended = Network(net.root, net.arcs | {(x, "left"), (x, "right")})
        for current in (net, extended):
            missing = tcs_survival_obstruction(current)
            assert not missing.arcs and missing.root in current.leaves
            assert min_reductions(current)
            for moves in min_reductions(current):
                if is_tcs(moves):
                    assert apply(current, moves).root != missing.root
            min_reductions.cache_clear()


def check_heredity(net):
    all_targets = set(targets(net))
    bad = stuck_display(net)
    assert (bad is None) == all(t.tree_child for t in all_targets)
    assert (bad is None) == all(not t.arcs or t.pairs for t in all_targets)
    if bad is not None:
        assert bad in all_targets and bad.arcs and not bad.pairs
        assert not bad.tree_child and not min_reductions(bad)
        for tc, sv in product((False, True), repeat=2):
            assert full_value(net, survival=sv, tree_child=tc) == inf
    else:
        assert all(next(reductions(t), None) is not None for t in all_targets)


def test_heredity():
    tree = to_network(("x", ("y", "z")))
    for schedule in product(permutations(("x", "y", "z"), 2), repeat=3):
        net = tree
        for idx, (x, y) in enumerate(schedule):
            net = insert_hybrid(net, x, y, idx)
        check_heredity(net)
    # The obstruction can lie above or below a nontrivial bridge.
    block = arcs("r", {"r": ["a", "u"], "a": ["u", "b"], "b": ["v", "y"],
                       "u": ["v"], "v": ["x"]})
    check_heredity(Network("s", block.arcs | {("s", "r"), ("s", "q")}))
    check_heredity(Network("r", block.arcs | {("x", "c"), ("x", "d")}))
    check_heredity(to_network(Gall(("a",), ("b",), Gall(("p",), (), "q"))))


def main():
    test_locks()
    test_heredity()
    stack = arcs("r", {"r": ["a", "u"], "a": ["u", "b"], "b": ["v", "y"],
                       "u": ["v"], "v": ["x"]})
    overlap = arcs("r", {"r": ["a", "c"], "a": ["u", "b"], "c": ["u", "d"],
                         "b": ["v", "p"], "d": ["v", "q"], "u": ["x"], "v": ["y"]})
    lone = arcs("r", {"r": ["a", "u"], "a": ["u", "v"], "u": ["v"], "v": ["x"]})
    assert lone.leaves == {"x"} and lone.arcs and not min_reductions(lone)
    assert lone in set(targets(stack)) and lone not in set(targets(stack, "orchard"))
    assert stack in set(targets(stack, "orchard")) and not stack.tree_child
    assert overlap.tree_child
    assert all(v is None for v in verify(lone).values())
    data = verify(stack)
    assert data["all", False, False] is None
    assert data["orchard", False, False] == 1 and data["tree_child", False, True] == 2
    assert all(v is None for v in verify(overlap).values())
    for spec in ["x", ("x", "y"), Gall(("x",), (), "h"), Gall(("x", "y"), (), "h")]:
        verify(to_network(spec))
    d = verify(to_network(Gall(("x",), ("y",), "h")))
    assert d["all", False, False] == d["all", False, True] == 3
    assert d["all", True, False] is None
    for invalid in [arcs("u", {"u": ["v"]}),
                    arcs("r", {"r": ["a", "b"], "u": ["v", "x"], "v": ["u", "y"]})]:
        try:
            exact_cover(invalid)
        except ValueError:
            continue
        raise AssertionError("invalid binary input accepted")
    print("Rooted-subgraph enumeration, candidate reductions and exhaustive minima agree.")


if __name__ == "__main__":
    main()
