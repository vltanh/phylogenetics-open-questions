"""Exact finite search on planted binary inputs with optional match and width limits."""

from itertools import combinations, combinations_with_replacement, permutations
from math import factorial

from chains import reduced_instances
from graphs import Rejected, Witness, fresh, order, profile, require, restricted
from markers import linear_extensions, maps
from ports import PAIRS, base_groups, join, quotient


def length_vectors(n, bound):
    """Weak compositions in order of increasing total."""
    if n == 1:
        for j in range(bound + 1):
            yield (j,)
        return

    def exact(m, remainder):
        if m == 1:
            yield (remainder,)
            return
        for d in range(remainder + 1):
            for tail in exact(m - 1, remainder - d):
                yield (d,) + tail

    for j in range(bound + 1):
        yield from exact(n, j)


def subdivisions(root, tree, anchors, size, locations=None):
    nodes = set(maps(root, tree)[0])
    eligible = sorted((u, v) for u, v in tree if v not in anchors and
                      (locations is None or (u, v) in locations))
    for picked in combinations_with_replacement(eligible, size):
        counts = {}
        for e in picked:
            counts[e] = counts.get(e, 0) + 1
        fresh_slots = fresh(set(nodes), "@slot")
        edges = set(tree)
        for (a, b), d in counts.items():
            edges.remove((a, b))
            path = [a] + [next(fresh_slots) for _ in range(d)] + [b]
            edges.update(zip(path, path[1:]))
        yield frozenset(edges)


def expanded(reduced, k):
    anchors = {path[0] for path in reduced.anchors}

    def rows(i, sizes):
        if i == 4:
            yield ()
            return
        for tree in subdivisions(reduced.root, reduced.trees[i], anchors, sizes[i]):
            for tail in rows(i + 1, sizes):
                yield (tree,) + tail

    for sizes in length_vectors(4, 4 * k):
        if max(sizes) <= k and (min(sizes) > 0 or len(reduced.taxa) == 1):
            yield from rows(0, sizes)


def prefixes(subset, tree):
    parent = {v: u for u, v in tree}
    pred = {}
    for v in subset:
        u = v
        pred[v] = set()
        while u in parent:
            u = parent[u]
            if u in subset:
                pred[v].add(u)
    return pred


def pairings(paths, slots, i, j, size, width):
    if size == 0:
        yield ()
        return
    if width == 0 or size > min(len(slots[i]), len(slots[j])):
        return
    use_all = width is None or factorial(size) <= width ** (2 * size)
    for X in combinations(slots[i], size):
        for Y in combinations(slots[j], size):
            if use_all:
                for perm in permutations(Y):
                    yield tuple(((i, a), (j, b)) for a, b in zip(X, perm))
            else:
                above = prefixes(X, paths[i])
                other = prefixes(Y, paths[j])
                for first in linear_extensions(set(X), above, width):
                    for second in linear_extensions(set(Y), other, width):
                        yield tuple(((i, a), (j, b)) for a, b in zip(first, second))


def guesses(root, taxa, paths, budget, width, slots=None):
    if slots is None:
        slots = [sorted(maps(root, t)[0].keys() - taxa - {root}) for t in paths]

    def choices(index, sizes):
        if index == len(PAIRS):
            yield ()
            return
        i, j = PAIRS[index]
        for front in pairings(paths, slots, i, j, sizes[index], width):
            for tail in choices(index + 1, sizes):
                yield front + tail

    for sizes in length_vectors(len(PAIRS), budget):
        yield from choices(0, sizes)


def directions(a, b):
    """Possible pairwise equalities on a binary output port."""
    if not a or not b:
        if not a and not b:
            yield ()
    elif len(a) == len(b) == 2:
        yield tuple(zip(a, b))
        yield tuple(zip(a, reversed(b)))
    else:
        for x in a:
            for y in b:
                yield ((x, y),)
        if len(a) == len(b) == 1:
            yield ()


def compatible(root, groups, parents, children, banned, limit):
    """A clique of incompatible parents requires distinct incoming edges."""
    here = set(groups.values())
    if any(groups[a] == groups[b] for a, b in banned):
        return False
    forbidden = {frozenset((groups[a], groups[b])) for a, b in banned}
    totals = [0] * 4
    colours = {g: {q[0] for q in g} for g in here}
    for group in here:
        if (0, root) in group:
            continue
        if len(group) == 4 and len({groups[t] for a in group for t in children[a]}) == 1:
            return False
        preceding = {groups[m] for a in group for m in parents[a]}
        if len(preceding) < 2:
            continue
        for size in range(len(preceding), 1, -1):
            if any(all(colours[g] & colours[h] or frozenset((g, h)) in forbidden
                       for g, h in combinations(clique, 2))
                   for clique in combinations(preceding, size)):
                for i in colours[group]:
                    totals[i] += size - 1
                    if totals[i] > limit:
                        return False
                break
    return True


def folds(root, taxa, paths, ties, limit, anchors=()):
    """Branch lazily on local tags at identified slots, then validate each quotient."""
    groups = base_groups(root, taxa, paths)
    parents, children = {}, {}
    for i, tree in enumerate(paths):
        ins, outs = maps(root, tree)
        for v in ins:
            parents[i, v] = tuple((i, u) for u in sorted(ins[v]))
            children[i, v] = tuple((i, u) for u in sorted(outs[v]))
    try:
        for a, b in ties:
            join(groups, a, b)
        for seq in anchors:
            for i in range(1, 4):
                join(groups, parents[0, seq[0]][0], parents[i, seq[0]][0])
    except Rejected:
        return

    def visit(current, seen, banned):
        todo = [(a, b) for group in set(current.values())
                for a, b in combinations(sorted(group), 2) if (a, b) not in seen]
        if not todo:
            try:
                yield quotient(root, taxa, paths, current, limit=limit)
            except Rejected:
                pass
            return
        a, b = min(todo, key=lambda t: (len(children[t[0]]) + len(children[t[1]]), t))
        inputs = [()]
        if parents[a] and parents[b]:
            x, y = parents[a][0], parents[b][0]
            if current[x] == current[y]:
                inputs = [((x, y),)]
            else:
                inputs.insert(0, ((x, y),))
        touching = {(x, y) for side in (parents, children) for x in side[a] for y in side[b]}
        for up in inputs:
            for down in directions(children[a], children[b]):
                extra = up + down
                avoid = banned | (touching - set(extra))
                merged = current.copy()
                try:
                    changed = False
                    for x, y in extra:
                        changed |= join(merged, x, y)
                    if not compatible(root, merged, parents, children, avoid, limit):
                        continue
                    if changed:
                        arcs = {(min(merged[i, x]), min(merged[i, y]))
                                for i, t in enumerate(paths) for x, y in t}
                        order(*maps(min(merged[0, root]), arcs))
                except Rejected:
                    continue
                yield from visit(merged, seen | {(a, b)}, avoid)

    def neighbours(slot, side):
        return {groups[x] for x in side[slot]}

    finished = {(a, b) for group in set(groups.values()) for a, b in combinations(sorted(group), 2)
                if all(neighbours(a, side) == neighbours(b, side) for side in (parents, children))}
    yield from visit(groups, finished, set())


def descendants(root, tree, taxa):
    parents, children = maps(root, tree)
    leaves = {}
    for v in reversed(order(parents, children)):
        leaves[v] = (frozenset({v}) if v in taxa
                     else frozenset().union(*(leaves[w] for w in children[v])))
    return leaves


def one_tip(root, taxa, trees, k):
    """Test insertions at different edges of one common backbone."""
    if len(taxa) < 2:
        return None
    for x in sorted(taxa):
        reduced = taxa - {x}
        cores = restricted(root, trees, reduced)
        if len({profile(root, core, reduced) for core in cores}) > 1:
            continue
        base = cores[0]
        code = descendants(root, base, reduced)
        location = {code[v]: (u, v) for u, v in base}
        choices = []
        for tree in trees:
            parents, children = maps(root, tree)
            (p,) = parents[x]
            (sibling,) = children[p] - {x}
            choices.append(location[descendants(root, tree, taxa)[sibling]])
        if len(set(choices)) > k + 1:
            continue
        labels = fresh(set(maps(root, base)[0]) | {x}, "@attach")
        insertions = {edge: next(labels) for edge in sorted(set(choices))}
        skeleton = set(base)
        for (u, v), node in insertions.items():
            skeleton.remove((u, v))
            skeleton.update({(u, node), (node, v)})
        images = tuple(frozenset(skeleton | {(insertions[e], x)}) for e in choices)
        result = Witness(root, frozenset(taxa), frozenset().union(*images), images)
        expected = tuple(profile(root, t, taxa) for t in trees)
        return result.check(expected=expected, limit=k, compact=True).ordinary()
    return None


def search(root, taxa, trees, k, *, matches=None, width=None, shortcut=True):
    """Return a checked binary witness. A negative restricted run only excludes its promise."""
    if k < 0 or (matches is not None and matches < 0) or (width is not None and width < 0):
        raise ValueError("bounds must be nonnegative")
    budget = k if matches is None else min(k, matches)
    require(len(trees) == 4, "expected four trees")
    taxa = frozenset(taxa)
    distinct = {profile(root, t, taxa, binary=True) for t in trees}
    if (len(distinct) - 1).bit_length() > k:
        return None
    if shortcut:
        witness = one_tip(root, taxa, trees, k)
        if witness is not None:
            return witness
    for reduced in reduced_instances(root, taxa, trees, k):
        for paths in expanded(reduced, k):
            for ties in guesses(root, reduced.taxa, paths, budget, width):
                for network in folds(root, reduced.taxa, paths, ties, k, reduced.anchors):
                    try:
                        return reduced.restore(network).ordinary()
                    except Rejected:
                        pass
    return None
