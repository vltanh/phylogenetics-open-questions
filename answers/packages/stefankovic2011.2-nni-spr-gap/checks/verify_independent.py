"""Enumerate small unrooted trees, SPR moves and minimum edge cuts directly."""

from itertools import product


def labelled_trees(n):
    def insert_leaf(current, i):
        if i == n:
            yield current
            return
        vertex = -i + 1
        for e in current:
            a, b = e
            expanded = current - {e} | {
                frozenset((vertex, x)) for x in (a, b, i)
            }
            yield from insert_leaf(expanded, i + 1)

    yield from insert_leaf({frozenset((-1, x)) for x in range(3)}, 3)


def component(edges, u):
    reached = {u}
    while True:
        expanded = reached.union(*(e for e in edges if e & reached))
        if expanded == reached:
            return reached
        reached = expanded


def canonical(side, leaves):
    return frozenset(side if 0 not in side else leaves - side)


def splits(tree, leaves):
    answer = set()
    for e in tree:
        side = component(tree - {e}, next(iter(e))) & leaves
        if 2 <= len(side) <= len(leaves) - 2:
            answer.add(canonical(side, leaves))
    return frozenset(answer)


def minimum_cut(tree, side):
    internal = sorted({u for e in tree for u in e if u < 0})
    return min(
        sum((a in colored) != (b in colored) for a, b in (tuple(e) for e in tree))
        for choices in product((False, True), repeat=len(internal))
        for colored in (side.union(u for u, bit in zip(internal, choices) if bit),)
    )


def spr(tree):
    for u, v in (pair for e in tree for pair in (tuple(e), tuple(reversed(tuple(e))))):
        cut = frozenset((u, v))
        remaining = tree - {cut}
        detached = component(remaining, u)
        incident = {e for e in remaining if v in e}
        if not incident:
            continue
        home = frozenset(set.union(*(set(e) for e in incident)) - {v})
        backbone = remaining - incident | {home}
        for e in backbone:
            if not e & detached and e != home:
                yield backbone - {e} | {cut} | {frozenset((v, x)) for x in e}


def nni(tree):
    for middle in tree:
        a, b = middle
        if a >= 0 or b >= 0:
            continue
        left = min(next(iter(e - {a})) for e in tree - {middle} if a in e)
        for e in tree - {middle}:
            if b in e:
                right = next(iter(e - {b}))
                yield tree - {frozenset((a, left)), e} | {
                    frozenset((a, right)), frozenset((b, left))
                }


def verify(n):
    leaves = set(range(n))
    states = {splits(tree, leaves): tree for tree in labelled_trees(n)}
    clade = {2, *range(5, n)}
    extra = {frozenset({2, *range(5, i + 1)}) for i in range(5, n)}
    core = [canonical(s, leaves) for s in (clade | {1}, {0, 4}, {1, 4}, {0, 3})]
    weights = dict(zip(core, (1, 2, 3, 1))) | dict.fromkeys(extra, 2)
    trap, mode = (frozenset(core[:2]) | extra, frozenset(core[2:]) | extra)
    scores = {
        sp: sum(w * minimum_cut(tree, s) for s, w in weights.items())
        for sp, tree in states.items()
    }
    assert scores[mode] < scores[trap]
    assert all(scores[splits(t, leaves)] > scores[trap] for t in nni(states[trap]))
    assert mode in {splits(t, leaves) for t in spr(states[trap])}
    for sp, tree in states.items():
        if sp != mode:
            assert scores[mode] < scores[sp]
            assert any(scores[splits(t, leaves)] < scores[sp] for t in spr(tree))
    if n > 6:
        return
    cut_tables = {
        sp: {s: minimum_cut(tree, s) for s in set().union(*states)}
        for sp, tree in states.items()
    }
    neighbors = {sp: {splits(t, leaves) for t in nni(tree)} for sp, tree in states.items()}
    for target in states:
        reached, pending = {target}, [target]
        for current in pending:
            for previous in neighbors[current] - reached:
                if all(cut_tables[current][s] <= cut_tables[previous][s] for s in target):
                    reached.add(previous)
                    pending.append(previous)
        assert reached == states.keys()


if __name__ == "__main__":
    for size in range(5, 8):
        verify(size)
    print("PASS: explicit split cuts, SPR descent, NNI trap and pure leading-score paths")
