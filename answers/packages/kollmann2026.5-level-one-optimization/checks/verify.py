"""Compare the symbolic recurrence with all graph reductions and displayed targets."""

from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from cover import covering_number, plan, sequence, tree_child_obstruction, tree_child_possible
from level_one import Gall, decompose, to_network
from oracle import apply, min_reductions, syntactic_cps


def is_tcs(moves):
    used_first = set()
    for x, y in moves:
        if y in used_first:
            return False
        used_first.add(x)
    return True


def targets(net):
    distinct = {}
    for size in range(1, len(net.leaves) + 1):
        for leaves in combinations(sorted(net.leaves), size):
            for target in net.restrictions(frozenset(leaves)):
                distinct[target.tree_key()] = target
    return tuple(distinct.values())


def coverage(targets, moves, winner=None):
    mask = 0
    for i, target in enumerate(targets):
        leaves = apply(target, moves).leaves
        if leaves == {winner} or (winner is None and len(leaves) == 1):
            mask |= 1 << i
    return mask


def optimum(masks, goal):
    available = sorted(set(masks), key=int.bit_count, reverse=True)
    rows = []
    for mask in available:
        if mask and not any(mask & row == mask for row in rows):
            rows.append(mask)
    choices = [[row for row in rows if row & (1 << bit)]
               for bit in range(goal.bit_length())]
    if any(not option for option in choices):
        return None
    from functools import cache

    @cache
    def need(left):
        if not left:
            return 0
        pivot = min((index for index in range(left.bit_length()) if left & (1 << index)),
                    key=lambda index: len(choices[index]))
        return 1 + min(need(left & ~row) for row in choices[pivot])

    return need(goal)


def check_graph(net, tcs_only=False):
    net.check_tree_child()
    known = targets(net)
    goal = (1 << len(known)) - 1
    node = decompose(net)
    rows, survival_rows, tcs_rows = [], [], []
    for moves in min_reductions(net):
        assert syntactic_cps(moves)
        winner, = apply(net, moves).leaves
        ordinary = coverage(known, moves)
        rows.append(ordinary)
        if not tcs_only:
            survival_rows.append(coverage(known, moves, winner))
        if is_tcs(moves):
            tcs_rows.append(ordinary)

    expected_tcs = covering_number(net, tree_child=True)
    assert expected_tcs == optimum(tcs_rows, goal)
    assert tree_child_possible(node) == (expected_tcs is not None)
    witness = tree_child_obstruction(node)
    assert (witness is None) == (expected_tcs is not None)
    if witness is not None:
        key = to_network(witness).tree_key()
        index = next(i for i, target in enumerate(known) if target.tree_key() == key)
        assert all(not (mask & (1 << index)) for mask in tcs_rows)
    if not tcs_only:
        compiled = plan(node)
        assert compiled.ordinary == optimum(rows, goal)
        for survival, wanted in [(False, compiled.ordinary), (True, compiled.weight)]:
            if survival:
                assert wanted == optimum(survival_rows, goal)
            union = 0
            for i in range(wanted):
                moves, winner = sequence(compiled, i, survival=survival)
                if not survival and expected_tcs is not None:
                    assert is_tcs(moves)
                assert tuple(moves) in min_reductions(net)
                assert apply(net, moves).leaves == {winner}
                union |= coverage(known, moves, winner if survival else None)
            assert union == goal
    min_reductions.cache_clear()
    return len(known), len(rows), len(tcs_rows)


def new_tree(stem, size):
    if size == 1:
        return f"{stem}0"
    return new_tree(stem, size - 1), f"{stem}{size - 1}"


def restricted_trees(tree, v):
    """All induced subtrees including the empty subtree, using child pairs."""
    if v in tree.leaves:
        return {None, v}
    a, b = sorted(tree.children[v])
    left = restricted_trees(tree, a)
    right = restricted_trees(tree, b)
    return left | right | {(x, y) for x in left if x is not None for y in right if y is not None}


def misses(wanted, moves, winner):
    """Replay below the root and then find the earliest remaining root cherry pick."""
    from functools import cache

    times = {}
    for i, (x, y) in enumerate(moves, 1):
        times.setdefault((x, y), []).append((i, y))
        times.setdefault((y, x), []).append((i, y))

    @cache
    def finish(t):
        if isinstance(t, str):
            return 0, t
        i, x = finish(t[0])
        j, y = finish(t[1])
        ready = max(i, j)
        for when, survivor in times.get((x, y), ()):
            if when > ready:
                return when, survivor
        return 0, None

    result = set()
    for tree in wanted:
        _, x = finish(tree)
        if x is None or (winner is not None and x != winner):
            result.add(tree)
    finish.cache_clear()
    return result


def check_rows(node, ordinary, survival):
    net = to_network(node)
    compiled = plan(decompose(net))
    assert (compiled.ordinary, compiled.weight) == (ordinary, survival)
    known = set()
    for tree in net.restrictions(net.leaves):
        known.update(restricted_trees(tree, tree.root))
    known.discard(None)
    for mode, limit in [(False, ordinary), (True, survival)]:
        pending = known.copy()
        seen = set()
        for row in range(limit):
            moves, winner = sequence(compiled, row, survival=mode)
            current = net
            assert syntactic_cps(moves) and tuple(moves) not in seen
            seen.add(tuple(moves))
            for move in moves:
                nxt = current.pick(move)
                assert nxt != current
                current = nxt
            assert current.leaves == {winner} and not current.arcs
            pending = misses(pending, moves, winner if mode else None)
        assert not pending, next(iter(pending), None)


def check_diamonds():
    def thick(prefix, x=2, y=2, z=2):
        a, b, h = (new_tree(prefix + stem, size) for stem, size in zip("abh", (x, y, z)))
        return Gall((a,), (b,), h)

    left, right = thick("l"), thick("r")
    check_rows((left, right), 96, 96)
    check_rows(Gall((), (left,), right), 96, 106)
    check_rows((thick("l", 2, 3), right), 136, 136)
    check_rows((thick("l", 1, 3), right), 80, 80)
    check_rows(Gall((left,), (("u", "v"),), ("j", "k")), 40, 42)
    top = Gall((("u", "v"),), (("j", "k"),), left)
    p = plan(top)
    assert p.ordinary == 40 and p.weight is None
    for thunk in (lambda: sequence(p, 0, survival=True), lambda: plan((top, "q")),
                  lambda: plan((left, (right, "w")))):
        try:
            thunk()
        except ValueError:
            continue
        raise AssertionError("unsupported case accepted")
    from network import arcs
    for malformed in (arcs("r", {"r": ["a"]}),
                      arcs("r", {"r": ["a", "b"], "u": ["v", "t"], "v": ["u", "w"]}),
                      arcs("r", {"r": ["p", "q"], "p": ["x", "y"], "q": ["x", "y"],
                                 "x": ["a"], "y": ["b"]})):
        try:
            covering_number(malformed)
        except ValueError:
            continue
        raise AssertionError("invalid network accepted")
    print("Verified nested and paired diamond covers on all restricted switchings.")


def main():
    check_diamonds()
    examples = [new_tree("t", k) for k in range(1, 7)]
    for x, y, z in product(range(1, 4), repeat=3):
        if x+y+z > 6:
            continue
        a, b, h = (new_tree(stem, size) for stem, size in zip("abh", (x,y,z)))
        examples.extend([Gall((), (a,b), h), Gall((a,), (b,), h)])
        if y == 1:
            examples.append(Gall((), (a,), h))
    x = Gall((), ("j",), "k")
    y = Gall((), ("p", "q"), "r")
    small_diamond = Gall(("l",), ("m",), "n")
    examples += [(small_diamond, "a"), Gall((), ("a",small_diamond), "b"),
                 (Gall(("a",), ("b",), ("c", "d")), "k"),
                 (Gall((("a", "b"),), (("c", "d"),), "h"), "k"),
                 (x, ("c", "d")), Gall((), (x,), "a"), Gall((), ("a", x), "b"),
                 Gall((), ("a", "b"), y), Gall((x,), ("a",), ("b", "c")),
                 Gall((), (x, "a"), ("b", "c")), Gall((), (("a","b"), "c"), ("d","e"))]
    larger = [Gall((), ("a","b","c"), "h"), Gall(("a","b"), ("c",), "h"),
              Gall(("a","b"), ("c","d"), "h"), (x, Gall(("a",), ("b",), "h"))]
    dedup = {repr(example): example for example in examples}
    tally = [check_graph(to_network(example)) for example in dedup.values()]
    tally.extend(check_graph(to_network(example), tcs_only=True) for example in larger)
    target_count, sequence_count, tcs_count = map(sum, zip(*tally))
    print(f"Cross-checked {len(tally)} networks, {target_count} distinct displays, "
          f"{sequence_count} minimal CPSs and {tcs_count} TCSs.")


if __name__ == "__main__":
    main()
