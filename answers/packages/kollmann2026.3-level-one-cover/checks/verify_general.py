"""Independent row enumeration, marked masks, and local certificates."""
from dataclasses import replace

from general import (MaskSearch, align_cover, align_row, atoms, finite_cover, first_trap, full_trees, hierarchy,
                     masks, obstruction, project, update)
from network import Network, apply, arcs, common_minimal, min_reductions, one_row, syntactic_cps


def stack():
    return arcs("r", {"r": ("p", "q"), "p": ("d", "h"), "q": ("s", "t"),
                      "s": ("b", "u"), "u": ("a", "h"), "t": ("e", "k"),
                      "h": ("k",), "k": ("c",)})


def fan():
    return arcs("r", {"r": ("d", "p", "h"), "p": ("a", "q"),
                      "q": ("b", "u"), "u": ("e", "h"), "h": ("c",)})


def examples():
    yield Network("a", frozenset())
    yield arcs("r", {"r": ("a", "b", "c", "d")})
    yield arcs("r", {"r": ("a", "f", "b"), "f": ("c", "d", "e")})
    yield stack()
    yield fan()
    yield arcs("r", {"r": ("p", "q"), "p": ("h", "k"), "q": ("h", "k"),
                     "h": ("a",), "k": ("b",)})
    yield arcs("r", {"r": ("p", "q", "t"), "p": ("x", "y", "h"), "q": ("z", "h"),
                     "t": ("h", "w"), "h": ("a",)})
    yield arcs("r", {"r": ("p", "q", "h", "a"), "p": ("h", "b"),
                     "q": ("h", "c"), "h": ("y",)})
    yield arcs("r", {"r": ("p", "q", "t"), "p": ("a", "h"), "q": ("b", "h"),
                     "t": ("k", "c"), "h": ("k",), "k": ("d",)})
    yield arcs("r", {"r": ("p", "t"), "p": ("a", "b", "h"), "t": ("d", "h"),
                     "h": ("c",)})


def replay(net, full, retained, row, mode, agree=False):
    target = next(full.restrictions(retained))
    deck = hierarchy(full)
    assert hierarchy(target) == project(deck, retained)
    assert syntactic_cps(row)
    for p in row:
        following = net.pick(p, mode)
        assert following != net and len(following.arcs) < len(net.arcs)
        net = following
        retained = update(deck, retained, p)
        target = target.pick(p, mode)
        assert target.leaves == retained and hierarchy(target) == project(deck, retained)
    assert not net.arcs and not target.arcs
    if agree:
        assert net.root == target.root


def direct(net, mode):
    rows = min_reductions(net, mode)
    failures = set()
    aligned_rows = {(r, x): align_row(net, r, x, mode) for r in rows for x in net.leaves}
    family = align_cover(net, rows, mode)
    assert set(aligned_rows.values()) == family <= set(rows)
    assert len(family) <= len(rows) * len(net.leaves)
    for (_, x), aligned_row in aligned_rows.items():
        assert apply(net, aligned_row, mode).root == x
    for full in full_trees(net):
        full.validate()
        table = MaskSearch(net, full, mode)
        same = MaskSearch(net, full, mode, aligned=True)
        for labelset in masks(net.leaves):
            target = next(full.restrictions(labelset))
            accepted = [r for r in rows if not apply(target, r, mode).arcs]
            for r in accepted:
                survivor = apply(target, r, mode).root
                result = apply(target, aligned_rows[r, survivor], mode)
                assert not result.arcs and result.root == survivor
            answer = table.solve(labelset)
            aligned = same.solve(labelset)
            assert bool(accepted) == (answer is not None) == (aligned is not None)
            assert bool(accepted) == (common_minimal(net, target, mode) is not None)
            if accepted:
                assert answer in accepted and aligned in accepted
                replay(net, full, labelset, answer, mode)
                replay(net, full, labelset, aligned, mode, agree=True)
            else:
                failures.add(hierarchy(target))
                trap = table.trap(labelset)
                assert trap.verify()
                assert not replace(trap, states=frozenset()).verify()
    assert (not failures) == finite_cover(net, mode)
    if rows:
        assert {apply(net, r, mode).root for r in rows} == net.leaves
    else:
        assert one_row(net, mode) is None
    return failures


def graft(upper, port, lower):
    assert port in upper.leaves and not (set(upper.children) & set(lower.children))
    top = frozenset((u, lower.root if v == port else v) for u, v in upper.arcs)
    root = lower.root if upper.root == port else upper.root
    return Network(root, top | lower.arcs).validate()


def all_targets(net):
    return {tree for mask in masks(net.leaves) for tree in net.restrictions(mask)}


def check_parts(net):
    """Enumerate one-parent parts without specifying a switching or initial mask."""
    arcs = sorted(net.arcs)
    parts = set()
    for bits in range(1 << len(arcs)):
        selected = frozenset(e for i, e in enumerate(arcs) if bits & (1 << i))
        part = Network(net.root, selected)
        if any(len(parents) != 1 for v, parents in part.parents.items() if v != net.root):
            continue
        if part.leaves <= net.leaves:
            parts.add(part.suppress().validate())
    routed = all_targets(net)
    assert parts == routed
    for representative in routed:
        assert not representative.reticulations
        assert representative.leaves <= net.leaves


def check_projection(upper, port, lower):
    joined = graft(upper, port, lower)
    direct_targets = all_targets(joined)
    for mode in (False, True):
        upper_ok = one_row(upper, mode) is not None
        lower_ok = one_row(lower, True) is not None
        assert (one_row(joined, mode) is not None) == (upper_ok and lower_ok)
        seen = set()
        failures = []
        for tree in all_targets(upper):
            top = common_minimal(upper, tree, mode) is not None
            options = all_targets(lower) if port in tree.leaves else {None}
            for sub in options:
                if sub is None:
                    target, hit = tree, top and lower_ok
                else:
                    target = graft(tree, port, sub)
                    assert len(target.leaves) + 1 == len(tree.leaves) + len(sub.leaves)
                    hit = top and common_minimal(lower, sub, True) is not None
                seen.add(target)
                assert (common_minimal(joined, target, mode) is not None) == hit
                if not hit:
                    failures.append(target)
        assert seen == direct_targets
        assert finite_cover(joined, mode) == (not failures)
        least = obstruction(joined, mode)
        if failures:
            assert any(hierarchy(least) == hierarchy(t) for t in failures)
            assert len(least.leaves) == min(len(t.leaves) for t in failures)
        else:
            assert least is None
        one_row.cache_clear()
        common_minimal.cache_clear()


def check_bridges():
    fork = arcs("R", {"R": ("P", "Z")})
    stuck = arcs("r", {"r": ("p", "q"), "p": ("h", "k"), "q": ("h", "k"),
                       "h": ("a",), "k": ("b",)})
    check_projection(fork, "P", fan())
    check_projection(fork, "P", stuck)
    check_projection(stack(), "a", arcs("V", {"V": ("A", "B", "C")}))
    planted = graft(fork, "P", fan())
    assert not finite_cover(fan()) and finite_cover(fan(), True)
    assert finite_cover(planted)
    assert first_trap(planted) is None
    assert any(part == fan() and mode for part, mode in atoms(planted))
    grafted = graft(stack(), "a", arcs("W", {"W": ("A", "B", "C")}))
    bad = obstruction(grafted)
    assert bad is not None and bad.leaves == {"A", "b", "c", "d"}
    assert hierarchy(bad) in {hierarchy(t) for t in grafted.restrictions(bad.leaves)}
    assert common_minimal(grafted, bad, False) is None
    wrapped = graft(arcs("R", {"R": ("P", "Z")}), "P", stack())
    assert obstruction(wrapped).leaves == {"a", "b", "c", "d"}


def main():
    for net in examples():
        net.validate()
        check_parts(net)
        for mode in (False, True):
            failures = direct(net, mode)
            if net == stack():
                quartet = arcs("u0", {"u0": ("u1", "d"), "u1": ("u2", "c"),
                                      "u2": ("a", "b")})
                assert failures == {hierarchy(quartet)}
            if net == fan():
                assert bool(failures) != mode
                assert one_row(net, mode) is not None
            min_reductions.cache_clear()
            common_minimal.cache_clear()
            one_row.cache_clear()
    check_bridges()
    print("Representatives, rows, masks, traps, root conventions and cut projections agree.")


if __name__ == "__main__":
    main()
