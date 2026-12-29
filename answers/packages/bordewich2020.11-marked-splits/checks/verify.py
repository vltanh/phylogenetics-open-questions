"""Replay the combinatorial searches and independently validate binary witnesses."""

from argparse import ArgumentParser
from itertools import combinations, product
import json
from pathlib import Path
from random import Random
import sys

rootpath = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(rootpath / "algorithm"))
from chains import reduced_instances, strict_chains
from graphs import Rejected, Witness, maps, profile
from hulls import aligned, placement, with_forest
from markers import codes, deletion_forest, hull, invisible, linear_extensions, mark, prune, switchings
from ports import (closure, conflict_graph, conflicts, cover, cover_ties, decode, encode,
                   matched, opposite_ties, unresolved)
from search import guesses, pairings, search
from signature import decode as signature_decode, specimen


def powerset(items):
    for count in range(len(items) + 1):
        yield from combinations(items, count)


def projected_partitions(old, markers, root, taxa, tree):
    rep = {v: min(b) for b in old for v in b}
    rep.update({v: v for v in markers})
    representatives = set(rep.values())
    all_tips = taxa | markers
    tests = set(profile(root, tree, all_tips)) | {frozenset(all_tips), frozenset()}
    tests.update(frozenset({v}) for v in all_tips)
    projected = {frozenset(c & representatives) for c in tests}
    assert len(projected) <= 2 * len(representatives) + 1
    for selection in powerset(projected):
        buckets = {}
        for label, key in rep.items():
            buckets.setdefault(tuple(key in c for c in selection), set()).add(label)
        yield frozenset(frozenset(b) for b in buckets.values())


def analyse(w):
    w.check(compact=True)
    root, taxa, arcs, images = w.root, w.taxa, w.edges, w.images
    expected = tuple(codes(root, t, taxa) for t in images)
    assert len(conflicts(w)) <= w.rank
    trace, pos = encode(w, shuffle=Random(19443))
    opposite = opposite_ties(w, pos)
    assert decode(trace, opposite).rank == w.rank
    identified = closure(trace, opposite)
    for v in maps(root, arcs)[0]:
        assert len({identified[i, pos[i, v]] for i in range(4) if (i, v) in pos}) == 1
    ties = cover_ties(w, pos)
    groups = closure(trace, ties)
    assert not unresolved(w, pos, groups)
    assert len(ties) <= w.rank
    baseline = decode(trace)
    assert baseline.rank <= w.rank + len(unresolved(w, pos, closure(trace)))
    folded = decode(trace, ties, limit=w.rank)
    folded.ordinary().check(root, expected, w.rank)
    assert all(len(path) - len(tree) <= w.rank for path, tree in zip(images, w.trees))
    grown, markers, new, positions = mark(root, arcs, set(taxa), images)
    result = Witness(root, taxa | markers, grown, tuple(new)).check(compact=True)
    assert result.rank == w.rank
    assert len(markers) <= w.rank
    assert not invisible(root, grown, new)
    blocks, local, description, actual = specimen(root, grown, taxa | markers, new)
    assert signature_decode(blocks, local, description) == actual
    old_f = deletion_forest(root, arcs, set(taxa))
    fixed, slots = aligned(root, taxa, trace.paths, old_f)
    assert all(x in slots[i] for tie in opposite for i, x in tie)
    assert all(identified[a] == identified[b] for a, b in fixed)
    new_f = deletion_forest(root, grown, set(taxa) | markers)
    assert len(old_f) <= w.rank + 1
    assert old_f == {b - markers for b in new_f if b - markers}
    assert new_f in projected_partitions(old_f, markers, root, taxa, new[0])
    fully = all(v in maps(root, colour)[0] for v in positions for colour in images)
    extensions = []
    for old, img in zip(images, new):
        assert codes(root, old, taxa) == codes(root, prune(root, img, taxa), taxa)
        hulls = set().union(*(hull(old, b) for b in old_f))
        assert not hulls.intersection(positions)
        if fully:
            parents, _ = maps(root, img)
            attach = {v: next(iter(parents[z])) for v, (_, _, z) in positions.items()}
            pred = {v: {u for u in attach if v != u and attach[u] in hull(img, {root, attach[v]})}
                    for v in attach}
            extensions.append(set(linear_extensions(set(attach), pred, max(1, len(attach)))))
    if fully:
        assert set.intersection(*extensions)
    return len(markers), fully


def box(prefix):
    rows = {"R": ("t",), "t": ("p", "q"), "p": ("a", "x"), "q": ("b", "x"),
            "a": ("a1", "aa"), "aa": ("a2", "c"), "b": ("b1", "bb"),
            "bb": ("b2", "d"), "x": ("c", "d")}
    arcs = frozenset((prefix + u, prefix + v) for u, vs in rows.items() for v in vs)
    taxa = frozenset(prefix + v for v in ("a1", "a2", "b1", "b2", "c", "d"))
    return prefix + "R", arcs, taxa


def boxes():
    root, arcs, taxa = box("")
    available = sorted(set(switchings(root, arcs, taxa)), key=sorted)
    cases = set()
    for images in combinations(available, 4):
        if frozenset().union(*images) == arcs:
            sample = Witness(root, taxa, arcs, images)
            cases.add(analyse(sample))
    assert {(1, False), (1, True), (0, True)} <= cases
    other, arcs2, taxa2 = box("y")
    merged = frozenset((u, "yt" if v == "c" else v) for u, v in arcs) | {
        e for e in arcs2 if e[0] != other}
    leaves = (taxa - {"c"}) | taxa2
    images = list(switchings(root, merged, leaves))
    picked = []
    for a, b in product((False, True), repeat=2):
        candidate = next(t for t in images if
                         (("p", "x") in t) == a and (("x", "yt") in t) == b and
                         (("x", "d") in t) != b and (("yp", "yx") in t) == a and
                         (("yx", "yc") in t) == b and (("yx", "yd") in t) != b)
        picked.append(candidate)
    assert analyse(Witness(root, leaves, merged, tuple(picked))) == (2, True)
    assert len({codes(root, im, leaves) for im in picked}) == 4

    def collision(path):
        names = {"a1": "probe-0", "b1": "probe-node-1"}
        return frozenset((names.get(a, a), names.get(b, b)) for a, b in path)
    renamed = Witness(root, (leaves - {"a1", "b1"}) | {"probe-0", "probe-node-1"},
                      collision(merged), tuple(map(collision, picked)))
    assert analyse(renamed) == (2, True)
    return sorted(cases)

def braid(m):
    """Two unanchored pair trees feed switches whose other pairings terminate at tips."""
    root = "root"
    taxa = frozenset(f"y{i}" for i in range(m))
    def branch(prefix):
        edges = set()
        for k in range(m - 1):
            p = f"{prefix}{k}"
            q = f"{prefix}{k+1}" if k < m - 2 else f"x{m-1}"
            edges.update(((p, f"x{k}"), (p, q)))
        return edges
    paths = []
    for i in range(4):
        arm = "left" if i % 2 == 0 else "right"
        prefix = "ab" if i < 2 else "cd"
        path = {(root, "t"), ("t", arm), (arm, prefix + "0")} | branch(prefix)
        path.update((f"x{j}", f"y{(j + (i % 2)) % m}") for j in range(m))
        paths.append(frozenset(path))
    return Witness(root, taxa, frozenset().union(*paths), tuple(paths)).check(compact=True)


def braids():
    table = {}
    for m in (2, 3, 4, 7, 21):
        w = braid(m)
        trace, pos = encode(w, shuffle=Random(m))
        ties = cover_ties(w, pos)
        links, _ = conflict_graph(w)
        assert len(ties) == 1 and links
        plain = decode(trace)
        result = decode(trace, ties, limit=w.rank)
        assert plain.rank == 3 * m and result.rank == 2 * m + 2
        assert len(unresolved(w, pos, closure(trace))) == m
        assert not unresolved(w, pos, closure(trace, ties))
        result.ordinary()
        if m == 3:
            assert ties in guesses(w.root, w.taxa, trace.paths, 1, 1)
            try:
                closure(trace, [((0, "y0"), (1, "y1"))])
            except Rejected:
                pass
            else:
                raise AssertionError("distinct tips were joined")
            left = [pos[0, f"x{j}"] for j in range(m)]
            right = [pos[1, f"x{j}"] for j in range(m)]
            all_ties = tuple(matched(pos, 0, 1, f"x{j}") for j in range(m))
            assert not list(pairings(trace.paths, [left, right], 0, 1, m, 1))
            full = list(pairings(trace.paths, [left, right], 0, 1, m, m))
            assert full == list(pairings(trace.paths, [left, right], 0, 1, m, None))
            assert any(set(row) == set(all_ties) for row in full)
            spine = [pos[0, v] for v in ("t", "left", "ab0")]
            other = [pos[1, v] for v in ("t", "right", "ab0")]
            assert list(pairings(trace.paths, [spine, other], 0, 1, m, 1)) == [
                tuple(((0, x), (1, y)) for x, y in zip(spine, other))]
        table[str(m)] = {"no_clues": plain.rank, "one_clue": result.rank}
    return table


def cover_test():
    possible = list(product(range(3), range(3, 6)))
    for edges in powerset(possible):
        links = {a: {y for x, y in edges if x == a} for a in range(3)}
        size = min(len(s) for s in powerset(tuple(range(6)))
                   if all(a in s or b in s for a, b in edges))
        assert len(cover(links)) == size


def triple(a, b, c):
    return frozenset({("p", "r"), ("r", "q"), ("r", a), ("q", b), ("q", c)})


def triple_search(slow):
    tips = frozenset("abc")
    trees = [triple(*x) for x in ("abc", "bac", "cab")]
    sample = None
    for inputs in product(trees, repeat=4):
        expected = tuple(profile("p", t, tips) for t in inputs)
        rank = len(set(expected)) - 1
        if rank:
            assert search("p", tips, inputs, rank - 1) is None
        result = search("p", tips, inputs, rank)
        result.check("p", expected, rank)
        assert rank == result.rank
        if rank == 1 and sample is None:
            sample = list(sorted(result.edges))
    for selection in [(0, 0, 0, 0), (0, 0, 1, 1)] + ([(0, 1, 2, 0)] if slow else []):
        expected = tuple(profile("p", trees[i], tips) for i in selection)
        rank = len(set(expected)) - 1
        result = search("p", tips, tuple(trees[i] for i in selection),
                        rank, matches=0, shortcut=False)
        result.check("p", expected, rank)
        assert rank == result.rank
    return sample


def chain_test():
    rows = tuple(triple(*x) for x in ("cab", "bac", "cab", "bac"))
    tips = frozenset("abc")
    assert set(strict_chains("p", tips, rows)) == {("a",), ("b",), ("c",)}
    companions = (triple(*"fde"), triple(*"edf"))
    joined = tuple((left - {("p", "r")}) |
                   {(u.upper(), v.upper() if v in ("q", "r") else v)
                    for u, v in right if u != "p"} |
                   {("p", "hub"), ("hub", "r"), ("hub", "R")}
                   for left, right in product(rows[:2], companions))
    combined = frozenset("abcdef")
    assert len({profile("p", t, combined, binary=True) for t in joined}) == 4
    assert set(strict_chains("p", combined, joined)) == {(x,) for x in combined}
    parents = [{v: u for u, v in t} for t in rows]
    for y in "bc":
        assert all(ps["a"] == ps[y] or (ps[y], ps["a"]) in t for t, ps in zip(rows, parents))
    assert not all((ps["b"], ps["c"]) in t for t, ps in zip(rows, parents))
    assert not all((ps["c"], ps["b"]) in t for t, ps in zip(rows, parents))
    chain = tuple(f"t{i}" for i in range(14))
    branch = ["p"] + [f"h{i}" for i in range(len(chain))] + ["r"]
    extra = set(zip(branch, branch[1:])) | set(zip(branch[1:-1], chain))
    inputs = tuple((t - {("p", "r"), ("q", "a")}) | extra |
                   {("q", "inner"), ("inner", "a"), ("inner", "@node0")} for t in rows)
    taxa = tips | set(chain) | {"@node0"}
    instances = list(reduced_instances("p", taxa, inputs, 1))
    assert len(instances) == 1
    reduced = instances[0]
    assert reduced.anchors == (chain,) and reduced.history
    bare = search("p", reduced.taxa, reduced.trees, 1)
    stem = {("p", bare.root)}
    planted = Witness("p", reduced.taxa, bare.edges | stem, tuple(i | stem for i in bare.images))
    reduced.restore(planted).ordinary().check("p", reduced.expected, 1)
    result = search("p", taxa, inputs, 1, shortcut=False, matches=0)
    result.check("p", reduced.expected, 1)
    return {"input_taxa": len(taxa), "reduced_taxa": len(reduced.taxa), "rank": result.rank}


def forest_test():
    labels = tuple(f"t{i}" for i in range(64))
    rows = tuple(triple(*x) for x in ("cab", "bac", "cab", "bac"))
    branch = ["p"] + [f"h{i}" for i in range(len(labels))] + ["r"]
    extra = set(zip(branch, branch[1:])) | set(zip(branch[1:-1], labels))
    trees = tuple((t - {("p", "r")}) | extra for t in rows)
    taxa = frozenset("abc") | set(labels)
    forest = (frozenset({"a"}), taxa - {"a"} | {"p"})
    sizes = [len(x) for x in placement("p", taxa, trees, forest)]
    assert sizes == [4] * 4
    result = with_forest("p", taxa, trees, forest, 1, 0, 0)
    expected = tuple(profile("p", t, taxa) for t in trees)
    result.check("p", expected, 1)
    assert with_forest("p", taxa, trees, (taxa,), 1, 0) is None
    return {"taxa": len(taxa), "positions": sizes, "rank": result.rank}



def wire_test():
    from wire import Query, list_code_key, pair, read_network, solve

    def direct(bits):
        value = 0
        for b in reversed(bits):
            value = 1 + pair(int(b), value)
        return value

    words = ["".join(w) for length in range(10) for w in product("01", repeat=length)]
    assert sorted(words, key=direct) == sorted(words, key=list_code_key)

    def check(bits, full):
        q = Query.decode(bits)
        ok, word = solve(bits, full=full)
        assert ok
        root, nodes, arcs = read_network(word)
        ps, kids = maps(root, arcs)
        assert nodes == ps.keys() and len(arcs) + 1 <= len(nodes) + q.k
        assert {v[1] for v in nodes if not v[0]} == q.taxa
        assert root[0] and not ps[root] and len(kids[root]) == 2
        for v in nodes - {root}:
            d = len(ps[v]), len(kids[v])
            assert d in ({(1, 2), (2, 1)} if v[0] else {(1, 0)})
        # Reconstruct all switching clades from the output bits alone.
        unseen = set(nodes)
        schedule = []
        while unseen:
            tips = {v for v in unseen if not kids[v] & unseen}
            assert tips
            unseen -= tips
            schedule.extend(sorted(tips))
        others = sorted(nodes - {root})
        shown = set()
        for selection in product(*(ps[x] for x in others)):
            parent = dict(zip(others, selection))
            below = {x: set() if x[0] else {x[1]} for x in nodes}
            for v in schedule:
                if v != root:
                    below[parent[v]].update(below[v])
            assert below[root] == q.taxa
            shown.add(frozenset(frozenset(t) for t in below.values() if 1 < len(t) < len(q.taxa)))
        assert set(q.rows) <= shown
        return word

    pair_query = "1101011011111010111010100101111010010010010010011011101010010111001010101"
    pair_answer = "110011011010011000101110101100010011000101"
    assert check(pair_query, False) == pair_answer
    assert check(pair_query, True) == pair_answer

    for big in (1, 1 << 256):
        a, b, c = 0, big, big + 1
        taxa = frozenset({a, b, c})
        blocks = frozenset({frozenset({(0, a)}), frozenset({(1, 0), (0, b), (0, c)})})
        left = frozenset({frozenset({a, b})})
        right = frozenset({frozenset({a, c})})
        q = Query(1, 0, 0, taxa, (left, right, right, left), blocks)
        word = q.encode()
        assert Query.decode(word) == q
        assert check(word, True) == check(word, False)
        assert solve(word[:-1], full=True) == (False, "")
        assert solve(Query(0, 0, 0, taxa, q.rows, blocks).encode(), full=False) == (False, "")
        all_taxa = frozenset({frozenset().union(*blocks)})
        trivial = Query(0, 0, 0, taxa, (left,) * 4, all_taxa)
        check(trivial.encode(), True)
        impossible = Query(1, 1, 0, taxa, (right,) * 4, frozenset({frozenset({(1, 7)})}))
        assert solve(impossible.encode(), full=True) == (False, "")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--slow", action="store_true",
                        help="Run the rank-two triple search without the common-backbone shortcut.")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Run without Python optimization flags.")
    wire_test()
    cover_test()
    data = {"boxes": boxes(), "switches": braids(), "rank_one": triple_search(args.slow),
            "chains": chain_test(), "forest": forest_test()}
    rendered = json.dumps(data, sort_keys=True, indent=2) + "\n"
    path = Path(__file__).with_name("examples.json")
    if args.check:
        if path.read_text() != rendered:
            raise SystemExit("The recorded examples differ from the computed values.")
    else:
        path.write_text(rendered)
    print("Tree profiles, ports, anchors, ranks, forests, binary displays and encoded answers checked.")


if __name__ == "__main__":
    main()
