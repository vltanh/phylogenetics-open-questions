"""Exhaustive finite checks on retained-cycle targets and diamond cover values."""

from functools import cache, reduce
from itertools import combinations, product
from pathlib import Path
from operator import or_
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from exact import tcs_survival_obstruction
from level_one import Gall, decompose, to_network
from network_targets import (common_covering_sequence, diamond_cells, diamond_cover_size,
                             optimal_portfolio, optimal_size, orchard_obstruction, restriction,
                             tree_child_obstruction, diamond_turn)
from oracle import apply, min_reductions, syntactic_cps


def shape_key(node):
    if isinstance(node, str):
        return ("leaf", node)
    if isinstance(node, Gall):
        arms = tuple(sorted(tuple(map(shape_key, arm)) for arm in (node.left, node.right)))
        return ("gall", arms, shape_key(node.hybrid))
    return ("fork", tuple(sorted(map(shape_key, node))))


def key(net):
    return shape_key(decompose(net))


def targets(net):
    choices = [tuple([None] + [(p, h) for p in net.parents[h]]) for h in net.reticulations]
    known = {}
    for retained_count in range(1, len(net.leaves) + 1):
        for subset in combinations(sorted(net.leaves), retained_count):
            for variant in product(*choices):
                target = restriction(net, subset, (arc for arc in variant if arc is not None))
                target.check_tree_child()
                known[key(target)] = target
    return known


def is_tcs(moves):
    first = set()
    for x, y in moves:
        if y in first:
            return False
        first.add(x)
    return True


def optimum(masks, goal):
    choices = [[] for _ in range(goal.bit_length())]
    maximal = []
    for mask in sorted(set(masks), key=int.bit_count, reverse=True):
        if not mask or any(mask & bigger == mask for bigger in maximal):
            continue
        maximal.append(mask)
        for i in range(mask.bit_length()):
            if mask & (1 << i):
                choices[i].append(mask)
    if any(not rows for rows in choices):
        return None

    # Any two requests picked by the lower bound have disjoint row sets.
    overlap = [reduce(or_, rows) for rows in choices]
    order = sorted(range(len(choices)), key=lambda i: (len(choices[i]), overlap[i].bit_count()))

    def lower(left):
        size = 0
        for i in order:
            if left & (1 << i):
                size += 1
                left &= ~overlap[i]
        return size

    @cache
    def visit(left, budget):
        if not left:
            return True
        if lower(left) > budget:
            return False
        pivot = next(i for i in order if left & (1 << i))
        next_states = {left & ~row for row in choices[pivot]}
        return any(visit(state, budget - 1) for state in sorted(next_states, key=int.bit_count))

    return next(k for k in range(lower(goal), len(choices) + 1) if visit(goal, k))


def compare(spec):
    net = to_network(spec)
    known = targets(net)
    orchard = orchard_obstruction(net)
    constrained = tree_child_obstruction(net)
    if orchard is not None:
        assert len(orchard.leaves) == 2 and len(orchard.reticulations) == 1
    if constrained is not None:
        assert len(constrained.leaves) == 2

    enumeration = len(net.leaves) <= 6
    candidate_rows = min_reductions(net) if enumeration else ()
    tcs_rows = [row for row in candidate_rows if is_tcs(row)]
    missing = tcs_survival_obstruction(net)
    if net.reticulations:
        assert missing is not None and not missing.arcs and key(missing) in known
        assert all(apply(net, moves).root != missing.root for moves in tcs_rows)
    else:
        assert missing is None and set(tcs_rows) == set(candidate_rows)
    for witness, rows in ((orchard, candidate_rows), (constrained, tcs_rows)):
        if witness is not None:
            assert key(witness) in known
            assert all(apply(witness, moves).arcs for moves in rows)

    if orchard is None:
        for target in known.values():
            moves, winner = common_covering_sequence(net, target)
            assert syntactic_cps(moves)
            assert len(moves) == len(net.leaves) + len(net.reticulations) - 1
            current = net
            for pair in moves:
                reduced = current.pick(pair)
                assert reduced != current
                current = reduced
            final = apply(target, moves)
            assert not current.arcs and not final.arcs and final.root == current.root == winner

    exact_values = 0
    if enumeration:
        target_list = tuple(known.values())
        goal = (1 << len(target_list)) - 1
        masks, tcs_masks, survival_masks = [], [], []
        for moves in candidate_rows:
            outcomes = [apply(target, moves) for target in target_list]
            winner = apply(net, moves).root
            mask = sum(1 << i for i, final in enumerate(outcomes) if not final.arcs)
            survival_masks.append(sum(1 << i for i, final in enumerate(outcomes)
                                      if not final.arcs and winner == final.root))
            masks.append(mask)
            if is_tcs(moves):
                tcs_masks.append(mask)
        real = optimum(masks, goal)
        assert (real is None) == (orchard is not None)
        real_tcs = optimum(tcs_masks, goal)
        assert (real_tcs is None) == (constrained is not None)
        if real_tcs is not None:
            assert real == real_tcs
        survival = optimum(survival_masks, goal)
        assert (survival is None) == (orchard is not None)
        for common, value, scores in [(False, real, masks), (True, survival, survival_masks)]:
            if value is None:
                try:
                    optimal_size(net, survival=common)
                except ValueError:
                    continue
                raise AssertionError("expected an obstruction")
            wanted = optimal_size(net, survival=common)
            assert wanted == value, (spec, common, wanted, value)
            generated = tuple(optimal_portfolio(net, survival=common))
            assert len(set(generated)) == len(generated) == wanted
            lookup = dict(zip(candidate_rows, scores, strict=True))
            covered = 0
            for moves in generated:
                covered |= lookup[moves]
            assert covered == goal, (spec, common, wanted)
            if not common and real_tcs is not None:
                assert all(is_tcs(moves) for moves in generated)
            exact_values += 1
        min_reductions.cache_clear()
    return len(known), int(orchard is not None), int(constrained is not None), exact_values


def grid_requirements(x, y, z):
    return ({(i, j, k, mode) for i, j, k in product(range(x), range(y), range(z))
             for mode in ("A", "B")}
            | {(i, j, -1, "AB") for i, j in product(range(x), range(y))}
            | {(i, -1, k, "AH") for i, k in product(range(x), range(z))}
            | {(-1, j, k, "BH") for j, k in product(range(y), range(z))})


def grid_covers(row):
    i, j, k, kind = row
    if kind == "R":
        return {(i, j, k, "A"), (i, j, k, "B"), (i, j, -1, "AB")}
    if kind == "P_A":
        return {(i, j, k, "B"), (i, -1, k, "AH")}
    return {(i, j, k, "A"), (-1, j, k, "BH")}


def check_grids():
    count, exact = 0, 0
    for x, y, z in product(range(1, 9), repeat=3):
        requests = grid_requirements(x, y, z)
        rows = tuple(diamond_cells(x, y, z))
        assert len(rows) == len(set(rows)) == diamond_cover_size(x, y, z)
        assert frozenset().union(*(grid_covers(row) for row in rows)) == requests
        survive = [diamond_turn(x, y, z, idx) for idx in range(len(rows))]
        slots = set()
        for (i, j, k, mode), turn in zip(rows, survive, strict=True):
            if mode == "R":
                assert turn == "A"
            if turn == "A":
                slots.update({("A", i), ("AH", i, k)})
            elif turn == "B":
                slots.update({("B", j), ("BH", j, k)})
            else:
                assert turn == "H"
                slots.add(("H", k))
                slots.add(("BH", j, k) if mode == "P_A" else ("AH", i, k))
        expected = ({("A", i) for i in range(x)} | {("B", j) for j in range(y)}
                    | {("H", k) for k in range(z)}
                    | {("AH", i, k) for i in range(x) for k in range(z)}
                    | {("BH", j, k) for j in range(y) for k in range(z)})
        assert slots == expected
        count += 1
        if max(x, y, z) <= 2:
            mapping = {req: 1 << i for i, req in enumerate(requests)}
            masks = [sum(mapping[req] for req in grid_covers(row))
                     for row in product(range(x), range(y), range(z), ("R", "P_A", "P_B"))]
            assert len(rows) == optimum(masks, (1 << len(requests)) - 1)
            exact += 1
    return count, exact


def comb(stem, size):
    if size == 1:
        return stem + "0"
    return stem + str(size - 1), comb(stem, size - 1)


def check_streaming():
    nested = "h"
    for i in range(70):
        nested = Gall((f"t{i}",), (), nested)
    net = to_network(("outside", nested))
    assert optimal_size(net) == 2**70
    first = next(optimal_portfolio(net))
    assert syntactic_cps(first) and not apply(net, first).arcs


if __name__ == "__main__":
    check_streaming()
    examples = [comb("x", k) for k in range(1, 7)]
    for p, q in product(range(4), repeat=2):
        if 0 < p + q <= 5:
            left = tuple(f"a{i}" for i in range(p))
            right = tuple(f"b{i}" for i in range(q))
            examples.append(Gall(left, right, "h"))
    triangle = Gall(("j",), (), "k")
    diamond = Gall(("d",), ("e",), "f")
    bad = Gall(("g",), ("i", "m"), "n")
    examples += [(triangle, diamond), (triangle, "z"), (bad, diamond),
                 Gall((triangle,), (diamond,), "x"), Gall((), (triangle,), "a"),
                 Gall((), ("a",), triangle), Gall((triangle,), ("a",), "b"),
                 Gall(("a",), ("b",), triangle), Gall(("a",), (triangle,), "b"),
                 Gall((diamond,), (), triangle), Gall((bad,), (), triangle)]
    examples += [
        Gall((diamond,), ("j",), "k"), Gall(("j",), (diamond,), "k"),
        Gall(("j",), ("k",), diamond),
        Gall((diamond,), ("j",), ("g", "i")),
        Gall((("g", "i"),), (diamond,), "j"),
        Gall((triangle,), (("g", "i"),), ("m", "n")),
        (diamond, Gall(("a",), ("b",), "c")),
    ]
    for x, y, z in product(range(1, 4), repeat=3):
        if x+y+z <= 6:
            examples.append(Gall((comb("x", x),), (comb("y", y),), comb("z", z)))
    tally = [compare(spec) for spec in {repr(spec): spec for spec in examples}.values()]
    targets_seen, orchard_bad, tcs_bad, exact = map(sum, zip(*tally))
    counts, exact_grids = check_grids()
    print(f"Checked {targets_seen} distinct subnetworks of {len(tally)} references, "
          f"including {orchard_bad} orchard and {tcs_bad} tree-child obstructions.")
    print(f"Verified {exact} graph optima, {counts} diamond schedules and "
          f"{exact_grids} independent abstract grid optima.")
