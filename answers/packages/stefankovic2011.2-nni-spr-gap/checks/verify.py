"""Exact graph, cut-score, and heat-bath checks on synthetic tree states."""

from fractions import Fraction as Q
from pathlib import Path
import argparse
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from split_certificate import (BRIDGE, CORE, MODE, TRAP, core_score, cut_score, delete_leaf,
                               from_core, labelled_rooted_trees, leaf_spr_moves, lifted_splits,
                               nni, pure_dominance_census, repair_clade, replace)


def check_core():
    assert len(CORE) == 15 and {from_core(t) for t in CORE} == set(labelled_rooted_trees(4))
    assert core_score(MODE) == 10 and core_score(TRAP) == 11
    for t in CORE:
        ns = [s for s in CORE if s != t and set(s) & set(t)]
        assert {from_core(s) for s in ns} == set(nni(from_core(t)))
        if t == MODE:
            continue
        assert core_score(t) > 10
        if not leaf_spr_moves(t, MODE):
            assert leaf_spr_moves(t, BRIDGE)
            assert core_score(t) > core_score(BRIDGE) > core_score(MODE)
            assert leaf_spr_moves(BRIDGE, MODE)
    assert leaf_spr_moves(TRAP, MODE) == (4,)
    assert sorted(core_score(t) for t in CORE if t != TRAP and set(t) & set(TRAP)) == [12, 12, 12, 13]
    from_masks = lifted_splits(2)
    for t in CORE:
        assert core_score(t) == sum(w*cut_score(from_core(t), s) for s, w in from_masks.items())


def heat_bath(weights):
    matrix = []
    for start in CORE:
        row = {t: Q(0) for t in CORE}
        blocks = [
            (Q(1,7), [v for v in CORE if delete_leaf(v, a) == delete_leaf(start, a)])
            for a in range(5)
        ]
        blocks += [(Q(1,14), [v for v in CORE if c in v]) for c in start]
        blocks.append((Q(1, 7), [start]))
        for probability, block in blocks:
            normalizer = sum(weights[t] for t in block)
            for t in block:
                row[t] += probability * weights[t] / normalizer
        matrix.append(row)
    return dict(zip(CORE, matrix))


def check_heat_bath():
    weights = {v: Q(100) ** (14-core_score(v)) for v in CORE}
    matrix = heat_bath(weights)
    for u in CORE:
        assert sum(matrix[u].values()) == 1
        for v in CORE:
            assert weights[u] * matrix[u][v] == weights[v] * matrix[v][u]
        if u != MODE:
            assert sum(matrix[u][v]*matrix[v][MODE] for v in CORE) >= Q(1, 35)**2
    total = sum(weights.values())
    for u in CORE:
        x = {v: Q(int(v == u)) for v in CORE}
        for _ in range(12):
            x = {v: sum(x[t]*matrix[t][v] for t in CORE) for v in CORE}
        assert sum(abs(x[v] - weights[v]/total) for v in CORE)/2 < Q(1, 8)


def check_lift():
    count = 0
    for n, clade in ((6, (2, 5)), (7, (2, (5, 6))), (8, ((2, 5), (6, 7)))):
        weights = lifted_splits(clade)
        folded = {replace(from_core(t), 2, clade): core_score(t) for t in CORE}
        t0 = replace(from_core(TRAP), 2, clade)
        t1 = replace(from_core(MODE), 2, clade)
        def cuts(tree):
            return tuple(cut_score(tree, split) for split in weights)

        def value(tree):
            return sum(w*c for w,c in zip(weights.values(), cuts(tree)))

        assert all(value(t0) < value(t) for t in nni(t0))
        for tree in labelled_rooted_trees(n-1):
            assert tree == t1 or value(tree) > value(t1)
            repaired = repair_clade(tree, clade)
            if repaired is not None:
                assert all(a <= b for a, b in zip(cuts(repaired), cuts(tree)))
                assert value(repaired) < value(tree)
            else:
                assert tree in folded and value(tree) - value(t1) == folded[tree] - 10
            count += 1
    return count


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--pure-limit", type=int, default=8, choices=range(4, 10))
    limit = parser.parse_args().pure_limit
    check_core()
    check_heat_bath()
    print("15 core trees, exact heat-bath reversibility and mixing checks")
    print(f"{check_lift()} exact clade-lift checks")
    for n in range(4, limit+1):
        reps, pairs = pure_dominance_census(n)
        print(f"{n} taxa: {reps} target shapes, {pairs} pure dominance reachability checks")
