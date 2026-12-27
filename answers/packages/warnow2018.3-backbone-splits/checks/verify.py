"""Test allowed splits using independent enumeration of small labelled trees."""

from functools import cache
from itertools import combinations, product
from math import comb
from random import Random


def subsets(items):
    items = tuple(items)
    return (frozenset(p) for size in range(len(items) + 1)
            for p in combinations(items, size))


def graft(tree, edge, leaf):
    """Edges and leaves are integers, with negative internal identifiers."""
    u, v = edge
    new_vertex = min(min(pair) for pair in tree) - 1
    return (set(tree) - {edge} |
            {tuple(sorted((u, new_vertex))),
             tuple(sorted((v, new_vertex))), (new_vertex, leaf)})


@cache
def trees(leaves):
    if len(leaves) == 3:
        return (frozenset((-1, x) for x in leaves),)
    return tuple(frozenset(graft(tree, edge, leaves[-1]))
                 for tree in trees(leaves[:-1]) for edge in tree)


def side(tree, e):
    seen = {e[1]}
    agenda = [e[1]]
    while agenda:
        u = agenda.pop()
        for a, b in tree - {e}:
            if u not in (a, b):
                continue
            v = b if u == a else a
            if v not in seen:
                agenda.append(v)
                seen.add(v)
    return frozenset(seen)


def edge_sides(tree, leaves):
    leaves = frozenset(leaves)
    anchor = min(leaves)
    for e in tree:
        part = side(tree, e) & leaves
        yield e, leaves - part if anchor in part else part


def tree_splits(tree, leaves):
    return frozenset(s for _, s in edge_sides(tree, leaves) if s)


def attachment(splits, backbone, taxon):
    sides = {}
    for split in splits:
        projected = split & backbone
        if projected:
            sides.setdefault(projected, set()).add(taxon in split)
    edge, = (projected for projected, choices in sides.items() if len(choices) == 2)
    return edge


def candidate_splits(backbone, B, choices):
    """Enumerate the full split union via Theorem 1."""
    result = set()
    twigs = set()
    lift_count = 0
    for e in B:
        inside = set()
        optional = set()
        hanging = set()
        for x, allowed in choices.items():
            positive = any(f <= e for f in allowed)
            negative = any(not f < e for f in allowed)
            if positive and negative:
                optional.add(x)
            elif positive:
                inside.add(x)
            if e in allowed:
                hanging.add(x)
        result.update(e | inside | a for a in subsets(optional))
        lift_count += 2 ** len(optional)
        twigs.update(a for a in subsets(hanging) if a)
    result.update(twigs)
    assert len(result) == lift_count + len(twigs)
    assert all(s & backbone in B or not s & backbone for s in result)
    return result


def connected_hull(B, P):
    return frozenset(e for e in B if e in P or
                     (any(f < e for f in P) and any(not g <= e for g in P)))


def check_case(base, extra, graph, samples):
    C = frozenset(base)
    B = tree_splits(graph, C)
    full = C | frozenset(extra)
    options = []
    for tree in trees(tuple(sorted(full))):
        splits = tree_splits(tree, full)
        if frozenset(s & C for s in splits if s & C) == B:
            options.append((splits, tuple(attachment(splits, C, x) for x in extra)))
    for selected in samples:
        X = candidate_splits(C, B, dict(zip(extra, selected)))
        hulls = tuple(connected_hull(B, P) for P in selected)
        eligible = []
        feasible_positions = set()
        for splits, positions in options:
            valid = all(f in P for f, P in zip(positions, selected))
            if valid:
                eligible.append(splits)
            if splits <= X:
                feasible_positions.add(positions)
            if hulls == selected:
                assert valid == (splits <= X)
        assert X == set().union(*eligible)
        assert feasible_positions == set(product(*hulls))
        overlaps = [sum(e in P for P in hulls) for e in B]
        w = max(overlaps)
        assert 2 ** w <= len(X) <= sum(2 ** (n + 1) - 1 for n in overlaps)
        assert len(X) <= len(B) * (2 ** (w + 1) - 1)


def check_projection(B_vertices, graph):
    C = frozenset(B_vertices)
    x = max(C) + 1
    for S in subsets(C):
        if len(S) < 3:
            continue
        projected_edges = tree_splits(graph, S)
        inverse = {d: set() for d in projected_edges}
        for f, _ in edge_sides(graph, C):
            T = graft(graph, f, x)
            d = attachment(tree_splits(T, S | {x}), S, x)
            inverse[d].add(f)
        anchor = min(S)
        oriented = dict(edge_sides(graph, C))
        B = frozenset(oriented.values())
        for d, edges in inverse.items():
            assert edges
            assert tested_edges(B, S, d, anchor) == {oriented[f] for f in edges}
            # Calculate the minimal S-subtree without the placement formula.
            path = {f for f in graph if side(graph, f) & S and S - side(graph, f)}
            direct = {f for f, split in edge_sides(graph, S) if split == d}
            assert direct <= path
            pulled_back = set(direct)
            boundary = {v for e in direct for v in e
                        if sum(v in f for f in direct) == 2}
            while boundary:
                v = boundary.pop()
                for e in graph - path - pulled_back:
                    if v in e:
                        pulled_back.add(e)
                        boundary.update(set(e) - {v})
            assert edges == pulled_back


def project(split, observed, anchor):
    return observed - split if anchor in split else observed & split


def tested_edges(B, S, d, anchor):
    """Use only the two halfspace tests on oriented backbone sides."""
    along_path = [e for e in B if project(e, S, anchor) == d]

    def towards(z, e, f):
        return f <= e if z in e else not f < e

    return frozenset(f for f in B if all(
        any(towards(z, e, f) for e in along_path) for z in d | {anchor}))


def screen(pool, sources):
    def allowed(split):
        for leaves, splits in sources:
            projected = project(split, leaves, min(leaves))
            if projected and projected not in splits:
                return False
        return True

    return frozenset(s for s in pool if allowed(s))


def feasible(V, anchor, X):
    """Evaluate the Boolean recurrence in order of increasing cluster size."""
    marked = set()
    for s in sorted(X, key=len):
        if len(s) == 1 or any(u < s and s - u in marked for u in marked):
            marked.add(s)
    return V - {anchor} in marked


def reachable(V, anchor, X):
    """Mark productive clusters below the root using two size-ordered scans."""
    root = V - {anchor}
    ordered = sorted(X, key=len)
    productive = set()
    for s in ordered:
        if len(s) == 1 or any(u < s and s - u in productive for u in productive):
            productive.add(s)
    if anchor not in V or len(V) < 3 or root not in productive:
        return frozenset()
    marked = {root}
    for s in reversed(ordered):
        if s in marked:
            for u in productive:
                if u < s and s - u in productive:
                    marked.add(u)
    return frozenset(marked)


def prune(V, anchor, X):
    def compatible(s):
        return [t for t in X if s <= t or t <= s or not s & t]

    result = reachable(V, anchor, X)
    assert result == frozenset(s for s in X if feasible(V, anchor, compatible(s)))
    return result


def profile_pool(V, C, B, profile):
    choices = {}
    for x in V - C:
        choices[x] = set(B)
        for leaves, splits in profile:
            S = C & leaves
            if x not in leaves or len(S) < 3:
                continue
            for b in S:
                observed = {project(s, S | {x}, b) for s in splits} - {frozenset()}
                d = attachment(observed, S, x)
                if d in {project(e, S, b) for e in B}:
                    choices[x] &= tested_edges(B, S, d, b)
        assert connected_hull(B, choices[x]) == choices[x]
        if not choices[x]:
            return frozenset()
    X = candidate_splits(C, B, choices)
    screened = screen(X, profile)
    return prune(V, min(C), screened)


def check_profiles():
    """Compare anchored set operations with display tests on unrooted graphs."""
    V = frozenset(range(6))
    C = frozenset({1, 2, 3, 4})
    labelled = trees(tuple(sorted(V)))
    full = [tree_splits(t, V) for t in labelled]
    pool = set().union(*full)
    cases = [frozenset({0, 1, 2, 5}), frozenset({0, 1, 2, 3, 5}),
             frozenset({0, 2, 3, 4, 5}), frozenset({1, 2, 3, 5})]
    projections = {S: [tree_splits(t, S) for t in labelled] for S in [C, *cases]}
    for B in set(projections[C]):
        base = (C, B)
        for S in cases:
            for profile_splits in set(projections[S]):
                for extra in ([], [(cases[1], projections[cases[1]][0])]):
                    sources = [base, (S, profile_splits), *extra]
                    allowed = screen(pool, sources)
                    eligible = []
                    for j, splits in enumerate(full):
                        displayed = all(projections[L][j] == q for L, q in sources)
                        assert (splits <= allowed) == displayed
                        if displayed:
                            eligible.append(splits)
                    required = set().union(*eligible)
                    assert feasible(V, 0, allowed) == bool(eligible)
                    assert prune(V, 0, allowed) == required
                    expected = {project(s, V, min(C)) for s in required}
                    assert profile_pool(V, C, B, sources) == expected
    for X in (set(), pool, {s for s in pool if len(s) != 2},
              {s for s in pool if s != V - {0}}):
        expected = set().union(*(T for T in full if T <= X))
        assert prune(V, 0, X) == expected


def check_optimum_padding():
    U = frozenset(range(5))
    V = U | {5}
    old = [tree_splits(tree, U) for tree in trees(tuple(sorted(U)))[:5]]
    aux = [V - {x} for x in range(4)]
    assert all(any(set(q) <= X for X in [U, *aux]) for q in combinations(sorted(V), 4))
    auxiliary = [tree_splits(trees(tuple(sorted(X)))[i], X) for i, X in enumerate(aux)]

    def quartet_score(splits, leaves, source):
        return sum(
            frozenset((s & q) if min(q) not in s else (q - s)
                      for s in splits if s & q and q - s) ==
            frozenset((s & q) if min(q) not in s else (q - s)
                      for s in source if s & q and q - s)
            for tup in combinations(sorted(leaves), 4) for q in [frozenset(tup)]
        )

    all_old = [(sum(quartet_score(T, U, g) for g in old), T)
               for T in (tree_splits(t, U) for t in trees(tuple(sorted(U))))]
    optimal_score = max(s for s, _ in all_old)
    optimal = {T for s, T in all_old if s == optimal_score}
    multiplier = 4 * comb(len(U), 4) + 1
    new = []
    for graph in trees(tuple(sorted(V))):
        T = tree_splits(graph, V)
        previous = sum(quartet_score(T, U, g) for g in old)
        additional = sum(quartet_score(T, X, g) for X, g in zip(aux, auxiliary))
        new.append((multiplier * previous + additional, tree_splits(graph, U)))
    maximum = max(s for s, _ in new)
    assert all(T in optimal for s, T in new if s == maximum)


if __name__ == "__main__":
    configurations = 0
    random = Random(182018)
    for base_count, extra_count in [(3, 3), (4, 2), (4, 3), (5, 2)]:
        base = tuple(range(base_count))
        extra = tuple(range(base_count, base_count + extra_count))
        for graph in trees(base):
            B = sorted(tree_splits(graph, base), key=lambda s: sorted(s))
            choices = [P for P in subsets(B) if P]
            if (base_count, extra_count) in {(3, 3), (4, 2)}:
                selected = list(product(choices, repeat=extra_count))
            else:
                selected = [tuple(random.choice(choices) for _ in extra) for _ in range(45)]
            check_case(base, extra, graph, selected)
            check_projection(base, graph)
            configurations += len(selected)

    B = tree_splits(trees((0, 1, 2, 3))[0], range(4))
    internal = next(e for e in B if len(e) == 2)
    for w in range(1, 8):
        extras = range(4, 4 + w)
        X = candidate_splits(frozenset(range(4)), B, {x: {internal} for x in extras})
        assert len([s for s in X if s & frozenset(range(4)) == internal]) == 2 ** w

    check_profiles()
    check_optimum_padding()
    print(f"Checked {configurations} placement instances, restriction preimages, "
          "the 2^w example, hard profiles, pruning and quartet padding.")
