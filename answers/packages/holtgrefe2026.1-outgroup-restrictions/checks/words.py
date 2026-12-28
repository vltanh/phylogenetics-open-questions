"""Recover ordered chains of redundant blocks from ordinary binets and reduced views."""

from collections import Counter
from dataclasses import dataclass
from itertools import combinations
from pathlib import Path
from random import Random
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from checks.decks import rooted_key, sample_simple, validate
from mixed_graph import Network, components_and_links
from outgroup import Rooted, from_outgroup, reachable, rooted_neighbors


def renamed(tree, rng):
    ids = sorted({v for e in tree.arcs for v in e})
    labels = rng.sample(range(100, 100 + len(ids)), len(ids))
    replace = dict(zip(ids, labels))
    return Rooted(replace[tree.root], {k: replace[v] for k, v in tree.leaves.items()},
                  frozenset((replace[a], replace[b]) for a, b in tree.arcs))


def rank(tree):
    return len(tree.arcs) + 1 - len({v for e in tree.arcs for v in e})


def symbol(arcs, entry, exit_vertex):
    """Canonical directed type with entry and exit labels at indices 0 and 1."""
    graph = Network({"entry": entry, "exit": exit_vertex},
                    frozenset((u, v, True) for u, v in arcs))
    _, encoded = graph.signature()
    result = tuple((a, b) for a, b, _ in encoded)
    parents, children = rooted_neighbors(result)
    assert [v for v in parents if not parents[v]] == [0]
    assert [v for v in children if not children[v]] == [1]
    return result


@dataclass
class Block:
    vertices: set
    entry: int
    exit_vertex: int
    after: int
    code: tuple


def partition(tree):
    """List redundant blocks in their own coordinates and all directed cut arcs."""
    parts, cuts = components_and_links({(u, v, True) for u, v in tree.arcs})
    hidden = []
    for group, boundary in parts:
        if tree.root in group:
            assert len(boundary) >= 2
        elif len(group) > 1 and len(boundary) == 2:
            entry, = (v for _, v, _ in boundary if v in group)
            (end, after), = ((u, v) for u, v, _ in boundary if u in group)
            arcs = [(u, v) for u, v in tree.arcs if u in group and v in group]
            hidden.append(Block(group, entry, end, after, symbol(arcs, entry, end)))
    return hidden, {(u, v) for u, v, _ in cuts}


def clusters(view):
    hidden, cuts = partition(view)
    assert not hidden
    _, children = rooted_neighbors(view.arcs)
    result = {}
    for arc in cuts:
        below = reachable(arc[1], children)
        cl = frozenset(x for x, v in view.leaves.items() if v in below)
        assert cl and cl < view.leaves.keys() and cl not in result
        result[cl] = arc
    for a, b in combinations(result, 2):
        assert not a & b or a < b or b < a
    return result


def collapse(tree):
    """Delete every maximal chain, keeping the bypass arc and its true word."""
    hidden, cuts = partition(tree)
    start = {b.entry: b for b in hidden}
    forgotten = set().union(*(b.vertices for b in hidden))
    arcs = {(a, b) for a, b in tree.arcs if a not in forgotten and b not in forgotten}
    words = {}
    for a, b in cuts:
        if a in forgotten or b not in start:
            continue
        word = []
        while b in start:
            atom = start[b]
            word.append(atom.code)
            b = atom.after
        assert (a, b) not in arcs
        arcs.add((a, b))
        words[a, b] = tuple(word)
    assert sum(map(len, words.values())) == len(hidden)
    view = Rooted(tree.root, tree.leaves, frozenset(arcs))
    positions = clusters(view)
    assert set(words) <= set(positions.values())
    return view, {cl: words.get(e, ()) for cl, e in positions.items()}


def insert(view, words):
    arcs = set(view.arcs)
    fresh = max(max(e) for e in arcs) + 1
    positions = clusters(view)
    assert words.keys() <= positions.keys()
    for cl, seq in words.items():
        a, b = positions[cl]
        arcs.remove((a, b))
        for code in seq:
            arcs.add((a, fresh))
            arcs.update((fresh + x, fresh + y) for x, y in code)
            a = fresh + 1
            fresh += 1 + max(max(e) for e in code)
        arcs.add((a, b))
    return Rooted(view.root, view.leaves, frozenset(arcs))


def branch(binet, tags=None):
    """Read each branch from its pendant leaf back to the divergence."""
    assert len(binet.leaves) == 2
    hidden, cuts = partition(binet)
    by_exit = {b.exit_vertex: b for b in hidden}
    previous = {v: u for u, v in cuts}
    words = {}
    for x, v in binet.leaves.items():
        reverse = []
        while True:
            u = previous[v]
            if tags:
                reverse.extend(reversed(tags[u, v]))
            if u not in by_exit:
                break
            atom = by_exit[u]
            reverse.append(atom.code)
            v = atom.entry
        words[x] = tuple(reversed(reverse))
    assert sum(isinstance(t, tuple) for word in words.values() for t in word) == len(hidden)
    return words


class Layout:
    """Compute the literal and slot template from the reduced graph alone."""

    def __init__(self, view):
        self.view = view
        self.cuts = clusters(view)
        self.slot = {e: cl for cl, e in self.cuts.items()}
        self.parents, self.children = rooted_neighbors(view.arcs)
        # The path counts detect dominators independently of the ordinary restriction routine.
        self.order = [view.root]
        self.paths = {view.root: 1}
        for u in self.order:
            for v in self.children[u]:
                if self.parents[v] <= self.paths.keys() and v not in self.paths:
                    self.paths[v] = sum(self.paths[p] for p in self.parents[v])
                    self.order.append(v)
        assert len(self.order) == len(self.parents)
        self.starts = {}
        for k, leaf in view.leaves.items():
            to_leaf = {}
            for v in reversed(self.order):
                to_leaf[v] = int(v == leaf) + sum(to_leaf[w] for w in self.children[v])
            self.starts[k] = to_leaf

    def template(self, x, y):
        view = self.view
        keep = {k: view.leaves[k] for k in (x, y)}
        lsa = next(v for v in reversed(self.order) if all(
            self.paths[v] * self.starts[k][v] == self.paths[w] for k, w in keep.items()))
        present = {v for v in reachable(lsa, self.children)
                   if self.starts[x][v] or self.starts[y][v]}
        tags = {e: (self.slot[e],) if e in self.slot else ()
                for e in view.arcs if set(e) <= present}
        while True:
            parents, children = rooted_neighbors(tags)
            v = next((v for v in children if len(parents[v]) == len(children[v]) == 1), None)
            if v is not None:
                (a,), (b,) = parents[v], children[v]
                seq = tags.pop((a, v)) + tags.pop((v, b))
                if (a, b) in tags:
                    assert not tags[a, b] and not seq
                tags[a, b] = seq
            elif len(children[lsa]) == 1:
                w, = children[lsa]
                seq = tags.pop((lsa, w))
                assert not seq
                lsa = w
            else:
                break
        trimmed = Rooted(lsa, keep, frozenset(tags))
        assert rooted_key(trimmed) == rooted_key(view.rooted_restriction(keep))
        result = branch(trimmed, tags)
        for u, v in ((x, y), (y, x)):
            slots = [t for t in result[u] if isinstance(t, frozenset)]
            expected = [cl for cl in self.cuts if u in cl and v not in cl]
            assert slots == sorted(expected, key=len, reverse=True)
        return result


def fill(template, words):
    return tuple(b for t in template for b in (words[t] if isinstance(t, frozenset) else (t,)))


def recover(view, pairs, audit=None):
    """Read words by cancellation in order of increasing cut clusters."""
    layout = Layout(view)
    known = {}
    skeleton = {}
    for u, v in combinations(sorted(view.leaves), 2):
        t = layout.template(u, v)
        skeleton[u, v], skeleton[v, u] = t[u], t[v]
        if audit is not None:
            for seq in t.values():
                if any(isinstance(z, tuple) for z in seq) and sum(
                        isinstance(z, frozenset) for z in seq) > 1:
                    audit["mixed_templates"] += 1
    for cl in sorted(layout.cuts, key=lambda c: (len(c), sorted(c))):
        parent = min((d for d in layout.cuts if cl < d), key=len,
                     default=frozenset(view.leaves))
        u, v = min(cl), min(parent - cl)
        path = skeleton[u, v]
        j = path.index(cl)
        before, after = fill(path[:j], known), fill(path[j + 1:], known)
        text = pairs[u, v]
        assert len(text) >= len(before) + len(after)
        assert text[:len(before)] == before and text[len(text) - len(after):] == after
        known[cl] = text[len(before):len(text) - len(after)]
    for pair, seq in skeleton.items():
        assert fill(seq, known) == pairs[pair]
    return insert(view, known), known


def read_pairs(tree, rng):
    result = {}
    for x, y in combinations(sorted(tree.leaves), 2):
        binet = renamed(tree.rooted_restriction((x, y)), rng)
        data = branch(binet)
        result[x, y], result[y, x] = data[x], data[y]
    return result


def block_types():
    shapes = [
        ((0, 1), (0, 2), (1, 2), (1, 3), (2, 3)),
        ((0, 1), (0, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 5), (4, 5)),
        ((0, 1), (0, 2), (1, 3), (1, 4), (2, 3), (2, 5), (3, 4), (4, 5)),
        ((0, 1), (0, 2), (1, 3), (1, 4), (2, 4), (2, 5),
         (3, 5), (3, 6), (4, 6), (5, 7), (6, 7)),
    ]
    codes = tuple(symbol(g, 0, max(max(e) for e in g)) for g in shapes)
    assert len(set(codes)) == len(codes)
    return codes


def nested_view(extra):
    """Each visible diamond has an additional exit on its first arc."""
    arcs = {(0, 1)}
    leaves = {"w": 1}
    last, fresh = 0, 2
    for j in range(extra):
        arcs.update(((last, fresh), (fresh, fresh + 1)))
        leaves[f"p{j}"] = fresh + 1
        last = fresh
        fresh += 2
    for label in ("c", "d"):
        h, p, u, v, t, x = range(fresh, fresh + 6)
        fresh += 6
        arcs.update(((last, h), (h, t), (t, x), (t, p), (h, u), (p, u), (p, v), (u, v)))
        leaves[label] = x
        last = v
    arcs.update(((last, fresh), (fresh, fresh + 1), (fresh, fresh + 2)))
    leaves.update({"x": fresh + 1, "z": fresh + 2})
    return Rooted(0, leaves, frozenset(arcs))


def nested_example(extra=1):
    a, b, c, d = block_types()
    words = {frozenset("cdxz"): (a, b, c, a),
             frozenset("dxz"): (d, d),
             frozenset("xz"): (a, b),
             frozenset("x"): (b, c, a)}
    return insert(nested_view(extra), words)


def simple_cover(tree):
    """The added reticulation puts all the internal cuts on a cycle."""
    parents, _ = rooted_neighbors(tree.arcs)
    arcs = set(tree.arcs)
    a, b, h, y = range(max(parents) + 1, max(parents) + 5)
    for label, p in (("x", a), ("w", b)):
        v = tree.leaves[label]
        u, = parents[v]
        arcs.remove((u, v))
        arcs.update(((u, p), (p, v), (p, h)))
    arcs.add((h, y))
    result = Rooted(tree.root, tree.leaves | {"loss": y}, frozenset(arcs))
    assert validate(result) == rank(tree) + 1
    assert rooted_key(result.rooted_restriction(tree.leaves)) == rooted_key(tree)
    return result


def triangle_chain(count, *, hidden=False):
    """Attain r or r-1 charged reticulations at the boundary n = r + 2."""
    arcs, leaves = set(), {}
    tail = 0
    for i in range(count):
        b, t, h, x = range(4 * i + 1, 4 * i + 5)
        arcs.update(((tail, b), (b, t), (b, h), (t, h), (t, x)))
        leaves[f"t{i}"] = x
        tail = h
    if hidden:
        # A diamond with a pendant reticulation exit charges exactly one of its heads.
        for i in range(3):
            t, leaf = 4 * count + 1 + 2 * i, 4 * count + 2 + 2 * i
            arcs.update(((tail, t), (t, leaf)))
            leaves[f"w{i}"] = leaf
            tail = t
        b, p, q, v, z, h, x, y = range(4 * count + 7, 4 * count + 15)
        arcs.update(((0, b), (b, z), (z, p), (b, q), (p, q), (p, v), (q, v),
                     (v, x), (z, h), (tail, h), (h, y)))
        return Rooted(0, leaves | {"x": x, "loss": y}, frozenset(arcs))
    a, b, h, x, y, z = range(4 * count + 1, 4 * count + 7)
    arcs.update(((0, a), (a, b), (a, x), (b, y), (b, h), (tail, h), (h, z)))
    return Rooted(0, leaves | {"x": x, "y": y, "z": z}, frozenset(arcs))


def check_words(tree, rng, audit):
    validate(tree, simple=False)
    reduced, actual = collapse(tree)
    base = renamed(reduced, rng)
    pairs = read_pairs(tree, rng)
    restored, recovered = recover(base, pairs, audit)
    assert recovered == actual and rooted_key(restored) == rooted_key(tree)
    assert rooted_key(from_outgroup(tree.add_outgroup("o").normalized(), "o")) == rooted_key(base)
    return actual


def test_templates(rng, audit):
    tree = nested_example()
    words = check_words(tree, rng, audit)
    assert len([cl for cl in words if words[cl]]) == 4
    f = frozenset("cdxz")
    g = frozenset("dxz")
    assert words[f][0] == words[f][-1] and words[g][0] == words[g][1]
    assert words[f][1] != words[f][2] and len(words[f][1]) == len(words[f][2])
    view, _ = collapse(tree)
    template = Layout(view).template("x", "w")["x"]
    assert sum(isinstance(t, tuple) for t in template) == 2
    assert fill(template, words) == read_pairs(tree, rng)["x", "w"]
    # Cluster labels alone do not detect a transposition of equal-rank blocks.
    swap = words | {f: tuple(reversed(words[f]))}
    other = insert(view, swap)
    assert rank(other) == rank(tree)
    assert rooted_key(collapse(other)[0]) == rooted_key(view)
    assert rooted_key(other) != rooted_key(tree)
    assert read_pairs(tree, rng) != read_pairs(other, rng)
    check_words(other, rng, audit)


def test_cancellation(rng, audit):
    """Force a literal prefix and a nonempty, smaller-slot suffix in one cancellation."""
    a, b, c, _ = block_types()
    inner = insert(nested_view(0), {frozenset("xz"): (a, c, b)})
    base = simple_cover(inner)
    leaves = dict(base.leaves)
    leaves["0"] = leaves.pop("w")
    fresh = max(max(e) for e in base.arcs) + 1
    arcs = base.arcs | {(leaves["x"], fresh), (leaves["x"], fresh + 1)}
    leaves.update({"x": fresh, "z2": fresh + 1})
    parent = frozenset({"x", "z2"})
    view = Rooted(base.root, leaves, arcs)
    slots = Layout(view).template("x", "0")["x"]
    i = slots.index(parent)
    assert slots[:i] == (a, a, a, c, b) and slots[i + 1:] == (frozenset("x"),)
    tree = insert(view, {parent: (b, a, b), frozenset("x"): (a, b, a)})
    result = check_words(tree, rng, audit)
    assert result[parent] == (b, a, b)


def charges(net):
    parents, children = rooted_neighbors(net.arcs)
    retics = {h for h in parents if len(parents[h]) == 2}
    direct, triangle = {}, {}
    for label, leaf in net.leaves.items():
        t, = parents[leaf]
        if t in retics:
            direct[label] = t
        else:
            b, = parents[t]
            h, = children[t] - {leaf}
            if h in children[b]:
                triangle[label] = h
    hit = direct | triangle
    assert set(hit.values()) <= retics and len(set(hit.values())) == len(hit)
    return direct, triangle


def decode_views(views, rng, audit):
    """Use only labelled reduced cards to obtain binets and ordinary cards."""
    peak = max(map(rank, views.values()))
    good = sorted(x for x in views if rank(views[x]) == peak)
    if len(good) < 3:
        audit["short_probe_decks"] += 1
        return dict(views)
    pairs = {}
    for u, v in combinations(sorted(views), 2):
        x = next(x for x in good if x not in (u, v))
        binet = renamed(views[x].rooted_restriction((u, v)), rng)
        obs = branch(binet)
        pairs[u, v], pairs[v, u] = obs[u], obs[v]
    result = {}
    for x, view in views.items():
        result[x] = view if x in good else recover(view, pairs, audit)[0]
    return result


def check_deck(tree, rng, audit, *, strict=True):
    r = validate(tree)
    assert len(tree.leaves) >= 4
    direct, triangle = charges(tree)
    hit = direct | triangle
    cards, views = {}, {}
    hidden_count = 0
    top = tree.add_outgroup("o").normalized() if r <= 5 else None
    for x in tree.leaves:
        card = tree.rooted_restriction(tree.leaves.keys() - {x})
        cards[x] = card
        visible, words = collapse(card)
        anchored = card.add_outgroup("o").normalized()
        anchored_view = from_outgroup(anchored, "o")
        assert rooted_key(visible) == rooted_key(anchored_view)
        views[x] = renamed(anchored_view, rng)
        assert rank(views[x]) <= r
        assert (x in hit) == (rank(views[x]) < r)
        hidden, _ = partition(card)
        assert len(hidden) == sum(map(len, words.values()))
        if hidden:
            hidden_count += 1
        parents, _ = rooted_neighbors(card.arcs)
        for block in hidden:
            inside = {v for v in block.vertices if len(parents[v]) == 2}
            assert len(inside) >= 2
            assert not inside.intersection(triangle.values())
            assert len(inside.intersection(direct.values())) <= 1
            assert inside - set(hit.values())
        if top is not None:
            assert top.restricted(set(card.leaves) | {"o"}).signature() == anchored.signature()
    assert len(hit) <= r - int(hidden_count > 0)
    audit["largest_rank"] = max(r, audit["largest_rank"])
    audit["decks"] += 1
    audit["direct_charges"] += len(direct)
    audit["triangle_charges"] += len(triangle)
    audit["hidden_cards"] += hidden_count
    if strict:
        assert len(tree.leaves) >= max(2, r) + 2
        assert max(map(rank, views.values())) == r
        restored = decode_views(views, rng, audit)
        for x in cards:
            assert rooted_key(restored[x]) == rooted_key(cards[x])
        audit["ordinary_cards"] += len(cards)
    return hidden_count


def covered_chain(symbols):
    """Choose enough pendant exits for the single-deletion hypothesis."""
    a, b, c, d = block_types()
    alpha = {"a": a, "b": b, "c": c, "d": d}
    words = {frozenset(cl): tuple(alpha[z] for z in code) for cl, code in symbols.items()}
    base = nested_view(0)
    expected = rank(insert(base, words)) + 1
    extra = expected + 2 - (len(base.leaves) + 1)
    view = nested_view(extra)
    tree = simple_cover(insert(view, words))
    assert rank(tree) == expected and len(tree.leaves) == expected + 2
    return tree


def main():
    rng, audit = Random(271828), Counter()
    test_templates(rng, audit)
    test_cancellation(rng, audit)
    for n in (1, 2, 4, 7):
        tree = triangle_chain(n)
        assert sum(map(len, charges(tree))) == n + 1
        assert check_deck(tree, rng, audit) == 0
    for n in (0, 1, 3, 6):
        tree = triangle_chain(n, hidden=True)
        assert sum(map(len, charges(tree))) == n + 2 == rank(tree) - 1
        assert check_deck(tree, rng, audit) > 0
    for r in range(2, 8):
        for _ in range(3):
            check_deck(sample_simple(rng, r + 2, r), rng, audit)
    for r in (4, 6, 8):
        check_deck(sample_simple(rng, 4, r), rng, audit, strict=False)
    for seq in ({"x": "a"}, {"xz": "d"}, {"cdxz": "aba", "dxz": "c"},
                {"cdxz": "abca", "dxz": "dd", "xz": "ab", "x": "bca"}):
        assert check_deck(covered_chain(seq), rng, audit) > 0
    assert audit["mixed_templates"] > 0 and audit["short_probe_decks"] > 0
    print(json.dumps(audit, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
