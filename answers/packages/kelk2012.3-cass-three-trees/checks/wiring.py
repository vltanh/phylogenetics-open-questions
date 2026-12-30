"""Compare the indexed CASS diagrams and switching rows with explicit graphs."""

from dataclasses import dataclass
from itertools import product

import verify as v

w = v.json.loads((v.HERE / "witness.json").read_text())


def clades(tree):
    return list(map(v.mask, tree))


clusters = list(dict.fromkeys(c for tr in w["trees"] for c in clades(tr)))


def clips(cs, g):
    return list(dict.fromkeys(c & g for c in cs if c & g))


def cols(cs, blocks):
    return list(dict.fromkeys([*blocks, *cs, sum(blocks)]))


@dataclass
class Tape:
    size: int
    arcs: list
    tags: list

    def graph(self):
        return v.Network(
            self.size,
            tuple(self.arcs),
            tuple(
                (arc[1], g) for g, arc in zip(self.tags, self.arcs, strict=True) if g
            ),
        )


def tree(cs, blocks, m, top, stem):
    c = cols(cs, blocks)
    if not stem:
        c.remove(sum(blocks))
    pos = {u: j + m for j, u in enumerate(c)}
    return [
        (
            pos.get(min((d for d in c if d != u and d & u == u), default=None), top),
            pos[u],
        )
        for u in c
    ], [u if u in blocks else 0 for u in c]


def seed(cs, bs):
    top = len(cols(cs, bs))
    arcs, tags = tree(cs, bs, 0, top, True)
    return Tape(top + 1, arcs, tags)


def expand(t, cs, bs, gs):
    q = Tape(t.size, t.arcs.copy(), t.tags.copy())
    for g in gs:
        if g in bs:
            continue
        ix = q.tags.index(g)
        top = q.arcs[ix][1]
        a, tags = tree(clips(cs, g), [b for b in bs if b & g == b], q.size, top, False)
        q.tags[ix] = 0
        q.tags.extend(tags)
        q.arcs.extend(a)
        q.size += len(a)
    return q


def hang(t, x, i, j):
    a, b, h, z = range(t.size, t.size + 4)
    arcs = t.arcs.copy()
    U, V = arcs[i]
    S, T = arcs[j]
    arcs[i] = (a, V)
    arcs[j] = (b, T)
    arcs.extend([(U, a), (S if i != j else a, b), (a, h), (b, h), (h, z)])
    return Tape(t.size + 4, arcs, [*t.tags, 0, 0, 0, 0, x])


def descend(cs, bs, x, small, last):
    keep = [b for b in bs if b != x]
    before = clips(cs, sum(keep))
    if last or not x:
        return before, keep
    groups = list(v.maximal_st_sets(before, keep, small))
    groups.sort(
        key=lambda g: sum(1 << ix for ix, q in enumerate(reversed(keep)) if q & g)
    )
    new = [c for c in before if not any(c != g and g & c == c for g in groups)]
    return new, groups


def rows(t):
    """Keep an incoming edge at each reticulation and follow actual edge indices."""
    parents, children, order = v.topology(t.graph())
    slots = {arc: i for i, arc in enumerate(t.arcs)}
    assert len(slots) == len(t.arcs)
    retics = [u for u in order if len(parents[u]) > 1]
    for picked in product(*(parents[u] for u in retics)):
        selected = dict(zip(retics, picked, strict=True))
        retained = [selected.get(b, a) == a for a, b in t.arcs]
        paths = {order[0]: 0}
        below = dict(t.graph().leaves)
        for a in order:
            for b in children[a]:
                i = slots[a, b]
                if retained[i]:
                    assert b not in paths
                    paths[b] = paths[a] | (1 << i)
        assert len(paths) == len(order)
        for b in reversed(order[1:]):
            a = selected.get(b, parents[b][0])
            below[a] = below.get(a, 0) | below.get(b, 0)
        yield tuple(
            (paths[a], below.get(b, 0) if keep else 0)
            for (a, b), keep in zip(t.arcs, retained, strict=True)
        )


def attach_row(row, x, i, j, right):
    a, b = len(row), len(row) + 1

    def extend(path):
        return path | ((path >> i & 1) << a) | ((path >> j & 1) << b)

    path = row[j if right else i][0]

    def carry(k):
        return row[k][1] | (x if (path >> k & 1) else 0)

    lower = [
        (extend(p) | ((k == i) << a) | ((k == j) << b), carry(k))
        for k, (p, _) in enumerate(row)
    ]
    pa = extend(row[i][0])
    pb = pa | (1 << a) if i == j else extend(row[j][0])
    xa, xb = (0, x) if right else (x, 0)
    la, lb = pa | (1 << a), pb | (1 << b)
    pt = lb | (1 << (a + 3)) if right else la | (1 << (a + 2))
    return (
        *lower,
        (pa, carry(i) | (x if i == j else xa)),
        (pb, carry(j) | xb),
        (la, xa),
        (lb, xb),
        (pt, x),
    )


def checked_hang(t, x, i, j):
    assert 0 <= i <= j < len(t.arcs)
    expected = {
        attach_row(row, x, i, j, right) for row in rows(t) for right in (True, False)
    }
    result = hang(t, x, i, j)
    assert set(rows(result)) == expected
    return result


def replay(cs, bs, steps, small, relaxed=False):
    if not steps:
        assert v.laminar(cs)
        return seed(cs, bs)
    names, i, j = steps[0]
    x = v.mask(names)
    assert not x or x in bs
    rest = steps[1:]
    if relaxed:
        if names == [1]:
            assert v.mask([3, 4]) in descend(cs, bs, x, small, False)[1]
        elif names == [5]:
            assert rest[0][0] == []
        else:
            assert names == [] and not rest
    reduced, gs = descend(cs, bs, x, small, relaxed or not rest)
    t = expand(replay(reduced, gs, rest, small, relaxed), cs, bs, gs)
    assert i < j
    out = checked_hang(t, x, i, j)
    assert v.represents(out.graph(), cs)
    return out


def numbered(net, order):
    slots = {u: i for i, u in enumerate(order)}
    assert len(slots) == len(order) == net.size
    arcs = tuple(sorted((slots[a], slots[b]) for a, b in net.arcs))
    leaves = tuple(sorted((slots[a], x) for a, x in net.leaves))
    assert all(a < b for a, b in arcs)
    return v.Network(net.size, arcs, leaves)


def exact_pair_tests(t):
    for i in range(len(t.arcs)):
        for j in range(i, len(t.arcs)):
            checked_hang(t, 0, i, j)
            checked_hang(t, 256, i, j)


def main():
    for small in (True, False):
        four = replay(clusters, v.TAXA, w["level_four_slots"], small)
        assert four.arcs == list(map(tuple, w["slot_edges"]))
        assert four.tags == w["slot_tags"]
        raw = four.graph()
        result = v.clean(raw)
        assert v.simple_level(result) == 4 and v.represents(result, clusters)
        three = replay(clusters, v.TAXA, w["relaxed_slots"], small, True)
        clean = v.clean(three.graph())
        assert v.simple_level(clean) == 3 and v.represents(clean, clusters)
        order = [
            sorted(x for x in range(three.size) if x not in (11, 15, 21)).index(z)
            for z in w["relaxed_order"]
        ]
        fig = numbered(clean, order)
        assert fig.arcs == tuple(
            sorted((u, t) for u, adj in enumerate(w["figure_children"]) for t in adj)
        )
        assert fig.leaves == tuple(
            sorted((u, x) for x, u in zip(v.TAXA, w["figure_leaves"], strict=True))
        )
        print("Verified closure, distinct attachment slots and cleanup", small)
    # A fresh dummy or a fresh bit can attach on any edge, including a switched-off one.
    for t in (three, four):
        exact_pair_tests(t)
    print("Indexed rows agree with independently switched DAGs for every tested pair.")


if __name__ == "__main__":
    main()
