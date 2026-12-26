"""Exact masked-tree checks and an independent seeded two-state simulation."""

from fractions import Fraction as F
from itertools import combinations, product
from math import exp, log1p
from random import Random

from reconstruct import certified_topology, anchored_tree, anchored_topology, matching_topology, pair


def axis(tree):
    """Traverse a rooted tree whose internal vertices are represented by pairs."""
    if isinstance(tree, int):
        return frozenset((tree,)), set()
    a, ca = axis(tree[0])
    b, cb = axis(tree[1])
    return a | b, ca | cb | {a | b}


def additive(tree, anchor=0, step=F(1), leaf_steps=None):
    """The root neighbor of the anchor is at depth 2*step."""
    leaves, clades = axis(tree)
    depths = {v: (leaf_steps or {}).get(v, 7*step) for v in leaves}
    values = {pair(anchor, v): dv for v, dv in depths.items()}
    edges = []

    def visit(clade, depth, parent, h_parent):
        if isinstance(clade, int):
            edges.append((parent, clade, depths[clade]-h_parent))
            return
        edges.append((parent, clade, depth-h_parent))
        a, _ = axis(clade[0])
        b, _ = axis(clade[1])
        for x, y in product(a, b):
            values[pair(x, y)] = depths[x]+depths[y]-2*depth
        visit(clade[0], depth+step, clade, depth)
        visit(clade[1], depth+step, clade, depth)

    visit(tree, 2*step, anchor, 0)
    return leaves | {anchor}, clades, values, edges


def midpoint(x, y, mask):
    return {p: (x[p]+y[p])/2 for p in mask}


def exact_matching():
    checks = 0
    for nested in (((1, 2), 3), ((1, 3), 2), ((2, 3), 1)):
        taxa, target, full, _ = additive(nested)
        for k in range(3):
            for missing in combinations(full, k):
                if len({v for p in missing for v in p}) != 2*k:
                    continue
                observed = set(full)-set(missing)
                e = F(249, 1000) if missing else F(499, 1000)
                for signs in product((-1, 1), repeat=len(observed)):
                    noisy = {p: full[p]+e*s for p, s in zip(sorted(observed), signs)}
                    assert matching_topology(taxa, noisy, 0, 1) == target
                    checks += 1

    _, c1, d1, _ = additive(((1, 2), 3))
    _, c2, d2, _ = additive(((1, 3), 2))
    assert c1 != c2
    assert {p for p in d1 if d1[p] != d2[p]} == {(1, 2), (1, 3)}

    def quartet_metric(cherries, pending):
        return {pair(a, b): pending[a]+pending[b]+
                ((a in cherries) != (b in cherries))
                for a, b in combinations(range(4), 2)}
    d1 = quartet_metric({0, 1}, [F(2)]*4)
    d2 = quartet_metric({0, 2}, [F(11, 4), F(11, 4), F(7, 4), F(7, 4)])
    mask = set(d1)-{(0, 1)}
    assert max(abs(d1[p]-d2[p]) for p in mask) == F(1, 2)
    for d in (d1, d2):
        assert max(abs(d[p]-a) for p, a in midpoint(d1, d2, mask).items()) == F(1, 4)
    return checks


def anchor_witnesses(tree):
    if isinstance(tree, int):
        return []
    a, _ = axis(tree[0])
    b, _ = axis(tree[1])
    return [pair(min(a), min(b)), *anchor_witnesses(tree[0]), *anchor_witnesses(tree[1])]


def exact_anchor():
    taxa, c1, d1, _ = additive((((1, 2), 3), 4))
    _, c2, d2, _ = additive((((1, 2), 4), 3),
                              leaf_steps={1:F(19, 3), 2:F(23, 3), 3:F(19, 3), 4:F(23, 3)})
    assert c1 != c2
    mask = {(0, x) for x in range(1, 5)} | {(1, 2), (1, 3), (2, 4)}
    for truth, clades in ((d1, c1), (d2, c2)):
        observed = {p: truth[p] for p in mask}
        assert set(anchored_topology(taxa, observed, 0)) == clades
        assert max(abs(truth[p]-x) for p, x in midpoint(d1, d2, mask).items()) == F(1, 3)
        for signs in product((-1, 1), repeat=len(mask)):
            noisy = {p: observed[p]+F(333, 1000)*s for p, s in zip(sorted(mask), signs)}
            assert set(anchored_topology(taxa, noisy, 0)) == clades
    return 2**(len(mask)+1)


def depth_metric(leaves, internal):
    """Distances from given tip depths and nested internal clade depths."""
    pairs = {pair(0, i): value for i, value in leaves.items()}
    for i, j in combinations(sorted(leaves), 2):
        height = max(h for c, h in internal.items() if i in c and j in c)
        pairs[i, j] = leaves[i]+leaves[j]-2*height
    return pairs


def covered(clades, mask):
    for clade in clades:
        if not any({i, j} <= clade and
                   all(not {i, j} <= other for other in clades if other < clade)
                   for i, j in mask):
            return False
    return True


def uncovered_competitor():
    a = frozenset((1, 2))
    y = frozenset((1, 2, 3, 4))
    true = {a: F(4), a | {3}: F(3), y: F(2)}
    rival = {a: F(4), y-a: F(23, 6), y: F(5, 2)}
    dt = depth_metric({1: F(17, 3), 2: F(5), 3: F(7), 4: F(7)}, true)
    du = depth_metric({1: F(16, 3), 2: F(16, 3), 3: F(20, 3), 4: F(22, 3)}, rival)
    mask = {(0, x) for x in y} | {(1, 2), (1, 3), (2, 4)}
    assert covered(true, mask) and not covered(rival, mask)
    data = midpoint(dt, du, mask)
    for d in (dt, du):
        assert max(abs(d[p]-value) for p, value in data.items()) == F(1, 6)
    assert set(anchored_topology(range(5), data, 0)) == set(true)
    exact = {p: dt[p] for p in mask}
    assert max(abs(dt[p]-du[p]) for p in mask) == F(1, 3)
    for observations, threshold in ((exact, F(1, 3)), (data, F(1, 6))):
        assert certified_topology(range(5), observations, 0, threshold) is None
        assert certified_topology(range(5), observations, 0, threshold-F(1, 1000))
    # The error on a pendant length can exceed the length itself.
    short = {p: d - (F(199, 100) if 0 in p else 0) for p, d in exact.items()}
    shifted = {p: d - (F(1, 50) if 0 in p else 0) for p, d in short.items()}
    result = certified_topology(range(5), shifted, 0, F(1, 50))
    assert result and result[1][-1][2] < 0


def rooted_shapes(vertices):
    if len(vertices) == 1:
        yield vertices[0]
        return
    i, *others = vertices
    for size in range(len(others)):
        for left in combinations(others, size):
            right = tuple(v for v in others if v not in left)
            yield from product(rooted_shapes((i, *left)), rooted_shapes(right))


def all_witnesses(tree):
    if isinstance(tree, int):
        return []
    x, y = tree
    left, _ = axis(x)
    right, _ = axis(y)
    return [[pair(i, j) for i in left for j in right],
            *all_witnesses(x), *all_witnesses(y)]


def all_matchings(vertices):
    if not vertices:
        yield set()
        return
    i, *rest = vertices
    yield from all_matchings(rest)
    for j in rest:
        for m in all_matchings([k for k in rest if k != j]):
            yield m | {pair(i, j)}


def check_fit(taxa, data, true, epsilon):
    labels, merges, edges = anchored_tree(taxa, data, 0)
    members = [frozenset([v]) for v in labels]
    for l, r, h in merges:
        assert members[l].isdisjoint(members[r])
        c = members[l] | members[r]
        assert abs(h-true[c]) <= F(3, 2)*epsilon
        members.append(c)
    assert set(members[1:]) == set(true)
    assert len(edges) == 2*len(taxa)-3
    assert {v for _, v, _ in edges} == set(range(1, len(members)))
    for u, v, length in edges:
        assert length >= 0
        child = members[v]
        parent_depth = 0 if u == 0 else true[members[u]]
        bound = F(5, 2) if u == 0 or len(child) == 1 else 3
        assert abs(length-(true[child]-parent_depth)) <= bound*epsilon


def exact_shapes():
    taxa = list(range(6))
    matchings = list(all_matchings(taxa))
    shapes = list(rooted_shapes(taxa[1:]))
    assert len(shapes) == 105
    assert len(matchings) == 76
    for tree in shapes:
        _, target, full, edges = additive(tree)
        depth = {0: F(0)}
        for parent, child, length in edges:
            depth[child] = depth[parent]+length
        true = {axis(k)[0]: v
                for k, v in depth.items() if k != 0}
        for choices in product(*all_witnesses(tree)):
            mask = {(0, x) for x in taxa[1:]} | set(choices)
            assert len(mask) == 2*len(taxa)-3
            assert covered(target, mask)
            check_fit(taxa, {p: full[p] for p in mask}, true, F(0))
            e = F(333, 1000)
            data = {p: full[p] + (-1)**i*e for i, p in enumerate(sorted(mask))}
            check_fit(taxa, data, true, e)
            e = F(166, 1000)
            data = {p: full[p] + (-1)**i*e for i, p in enumerate(sorted(mask))}
            labels, merges = certified_topology(taxa, data, 0, e)
            members = [frozenset([x]) for x in labels]
            for i, j, _ in merges:
                members.append(members[i] | members[j])
            assert set(members[len(labels):]) == target
        for missing in matchings:
            e = F(249 if missing else 499, 1000)
            data = {p: full[p] + (-1)**i*e
                    for i, p in enumerate(sorted(set(full)-missing))}
            assert matching_topology(taxa, data, 0, 1) == target
    assert anchored_tree(taxa, {(0, x): F(7) for x in taxa[1:]}, 0) is None
    print('Verified minimal anchor covers, fitted lengths and matching masks on six taxa.')


def sample_distances(edges, blocks, loci_length, bound, rng):
    transitions = [(p, c, (1-exp(-2*float(length)))/2) for p, c, length in edges]
    mismatches, depths = {}, {}
    for locus in blocks:
        pairs = list(combinations(sorted(locus), 2))
        for p in pairs:
            depths[p] = depths.get(p, 0)+loci_length
            mismatches.setdefault(p, 0)
        for _ in range(loci_length):
            states = {0: rng.randrange(2)}
            for u, v, q in transitions:
                states[v] = states[u] ^ (rng.random() < q)
            for u, v in pairs:
                mismatches[u, v] += states[u] != states[v]
    clip = (1-exp(-2*bound))/2
    return {p: -log1p(-2*min(clip, c/depths[p]))/2 for p, c in mismatches.items()}


def experiment():
    rng = Random(4101)
    for label, tree in (("balanced", (((1, 2), (3, 4)), ((5, 6), 7))),
                        ("caterpillar", ((((((1, 2), 3), 4), 5), 6), 7))):
        step = F(1, 25)
        taxa, target, d, edges = additive(tree, step=step,
                                         leaf_steps={i: F(9+i%2)*step for i in range(1, 8)})
        cap = float(max(d.values()))
        blocks_a = [{0, x, y} for x, y in anchor_witnesses(tree)]
        blocks_b = [set(choice) for choice in product((0, 1), (2, 3), (4, 5), (6, 7))]
        for method, blocks, sizes in (("anchor-triple", blocks_a, (160, 5120)),
                                       ("paired-exclusion", blocks_b, (80, 5120))):
            for length in sizes:
                correct, abstained = 0, 0
                for _ in range(12):
                    noisy = sample_distances(edges, blocks, length, cap, rng)
                    if method == "anchor-triple":
                        observed = anchored_topology(taxa, noisy, 0)
                        answer = set(observed) if observed is not None else None
                    else:
                        answer = matching_topology(taxa, noisy, 0, float(step))
                    correct += answer == target
                    abstained += answer is None
                print(f"{label:11s} {method:16s} {length:4d} sites/locus  "
                      f"{correct:2d}/12 exact  {abstained:2d}/12 abstained")


def main():
    print(f"Verified {exact_matching()} matching-mask and {exact_anchor()} anchored "
          "corner perturbations, plus the exact obstructions.")
    uncovered_competitor()
    exact_shapes()
    experiment()


if __name__ == "__main__":
    main()
