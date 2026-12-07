"""Independent checks of state validity, compact arcs and exact objectives."""
from fractions import Fraction
from itertools import product
from math import prod
from random import Random

from flow import (C, D, I, CS, DS, IS, ONE, ZERO, direct_weight, edge_table,
                  emitted_states, factored_trellis, make_interface, rank_one, solve)

PARENTS = (0, 0, 1, 1, 2, 2)
LEAVES = (3, 4, 5, 6)


def literal_valid_states(parents):
    """Apply source definitions 5 and 6 directly to all 6^m label words."""
    inclusive = []
    for child, par in enumerate(parents, 1):
        ancestor_edges = {child - 1}
        while par:
            ancestor_edges.add(par - 1)
            par = parents[par - 1]
        inclusive.append(ancestor_edges)
    for state in product(range(6), repeat=len(parents)):
        insertion_edges = {e for e, value in enumerate(state) if value == I}
        if len(insertion_edges) > 1:
            continue
        if any(
            (value in (CS, DS, IS)) != (
                bool(insertion_edges - inclusive[e])
                or any(state[q] == D for q in inclusive[e] if q != e)
            )
            for e, value in enumerate(state)
        ):
            continue
        presence = [not insertion_edges]
        for p, value in zip(parents, state):
            presence.append(True if value == I else False if value == D else presence[p])
        yield state, presence


def literal_layer(left, right, tables):
    return [(s, t, value) for s in left for t in right
            if (value := direct_weight(tables, s, t))]


def check_transition(left, right, tables, full_check=False):
    arcs_in, arcs_out, width = make_interface(left, right, tables, full_check)
    lmap = {(s, z): weight for s, z, weight in arcs_in}
    rmap = {(z, t): weight for z, t, weight in arcs_out}
    mid = {z for _, z in lmap} & {z for z, _ in rmap}
    for s, t in product(left, right):
        routes = [lmap[s, z] * rmap[z, t] for z in mid
                  if (s, z) in lmap and (z, t) in rmap]
        weight = direct_weight(tables, s, t)
        assert routes == ([weight] if weight else [])
    return width


def table(rng):
    return edge_table(Fraction(rng.randrange(1, 5), 11), Fraction(rng.randrange(1, 5), 13),
                      Fraction(rng.randrange(2, 8), 11), Fraction(rng.randrange(3, 9), 13))


def check_source_states():
    all_valid = list(literal_valid_states(PARENTS))
    for symbols in product((0, 1, None), repeat=4):
        observed = {v: x for v, x in zip(LEAVES, symbols) if x is not None}
        expected = {s for s, output in all_valid
                    if all(output[v] == x for v, x in observed.items())}
        assert set(emitted_states(PARENTS, observed)) == expected
    print(f"81 complete and partial emissions checked against {len(all_valid)} literal states")


def check_random_trellises():
    rng = Random(20261203)
    c = (C,) * len(PARENTS)
    pairs = 0
    for _ in range(64):
        tables = [table(rng) for _ in PARENTS]
        middle = []
        for _ in range(5):
            present = set(rng.sample(LEAVES, rng.randrange(1, len(LEAVES) + 1)))
            observed = {v: int(v in present) for v in LEAVES}
            middle.append(tuple(emitted_states(PARENTS, observed)))
        domains = [(c,), *middle, (c,)]
        dense = [literal_layer(s, t, tables) for s, t in zip(domains, domains[1:])]
        for s, t in zip(domains, domains[1:]):
            check_transition(s, t, tables)
            pairs += len(s) * len(t)
        arcs, _, _ = factored_trellis(domains, tables)
        for maximum in (True, False):
            value, path = solve(arcs, c, c, maximum)
            assert value == solve(dense, c, c, maximum)[0]
            if path:
                projected = [s for s in path if len(s) == len(PARENTS)]
                assert len(projected) == len(domains)
                assert value == prod(direct_weight(tables, s, t)
                                     for s, t in zip(projected, projected[1:]))
    print(f"64 complete Viterbi and total-weight replays over {pairs} bridge pair checks")


def guarded_tree():
    # Root sides each have a permanently present guard leaf and a gappy quartet.
    parents = (0, 0, 1, 1, 2, 2, 4, 4, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10)
    left_cherry_tips = (11, 12, 13, 14)
    right_cherry_tips = (15, 16, 17, 18)
    leaves = (3, 5) + left_cherry_tips + right_cherry_tips
    return parents, leaves, left_cherry_tips, right_cherry_tips


def check_guarded_blocks():
    parents, leaves, missing_left, missing_right = guarded_tree()
    c = (C,) * len(parents)
    matrix = edge_table(Fraction(1, 4), Fraction(1, 5), Fraction(2, 3), Fraction(3, 4))
    tables = [matrix for _ in parents]
    left = tuple(emitted_states(parents, {v: int(v not in missing_left) for v in leaves}))
    right = tuple(emitted_states(parents, {v: int(v not in missing_right) for v in leaves}))
    domains = [(c,), left, right, (c,)]
    arcs, widths, dense_work = factored_trellis(domains, tables)
    assert widths == [1, 1, 1]
    assert len(left) == len(right) == 829
    # Remove the unique bridge vertices and solve each independent block.
    bridge = ((), ())
    for maximum in (False, True):
        factorized = (
            solve(arcs[:1], c, bridge, maximum)[0]
            * solve(arcs[1:3], bridge, bridge, maximum)[0]
            * solve(arcs[3:5], bridge, bridge, maximum)[0]
            * solve(arcs[5:], bridge, c, maximum)[0]
        )
        assert factorized == solve(arcs, c, c, maximum)[0] > 0
    print(f"guarded blocks: {len(left)} and {len(right)} states, "
          f"{dense_work} complete pairs, {sum(map(len, arcs))} positive arcs")


def check_rank():
    rng = Random(7)
    tables = [table(rng) for _ in PARENTS]
    states = tuple(emitted_states(PARENTS, {3: 1, 4: 0, 5: 0, 6: 0}))
    assert rank_one(states, states, lambda a, b: direct_weight(tables, a, b)) is None
    check_transition(states, states, tables, full_check=True)
    # This restricted kernel has rank one even though an edgewise test fails.
    equality = ((ONE, ZERO), (ZERO, ONE))
    left = [(0, 0), (1, 1)]
    right = [(0, 0), (1, 0)]
    all_one = ((ONE, ONE), (ONE, ONE))
    assert check_transition(left, right, (equality, equality), full_check=True) == 1
    assert check_transition(left, right, (equality, all_one)) == 2


if __name__ == "__main__":
    check_source_states()
    check_random_trellises()
    check_rank()
    check_guarded_blocks()
