#!/usr/bin/env python3
"""Exact one-site pair separation on binary tree-child networks through six leaves.

The root has no reticulation child. Every edge retained in a resolution
counts, including those incident to a unary vertex. Independent uniform
parent choices give the one-site profile regardless of switching rates.

Run with Python 3.11 or later and assertions enabled. No input files,
third-party libraries, floating-point comparisons or random choices.
"""

from collections import defaultdict
from functools import cache, lru_cache
from itertools import combinations, combinations_with_replacement, groupby, permutations, product
from math import comb, factorial, gcd


# Cutting every incoming reticulation edge gives a root tree and one
# descendant tree per reticulation. Each cut leaves a reference (i,) in
# its parent tree. The component at index i is the child of reticulation i.
# A terminal (0,) is an unlabelled leaf. Negative integers mark leaf names.
LEAF = (0,)


def branch(a, b):
    return (0, a, b) if a <= b else (0, b, a)


def canonical(forest):
    """Minimize over sibling orders and reticulation names, preserving any leaf names."""
    def encode(order):
        image = dict(zip(order, range(len(order)), strict=True))

        def visit(t):
            if len(t) == 3:
                return branch(visit(t[1]), visit(t[2]))
            return (image[t[0]],) if t[0] > 0 else t

        return tuple(visit(forest[i]) for i in order)

    return min(encode((0,) + p) for p in permutations(range(1, len(forest))))


def replace(forest, replacements):
    """Number the leaf occurrences in component order, left child first."""
    seen = 0

    def visit(t):
        nonlocal seen
        if len(t) == 3:
            return branch(visit(t[1]), visit(t[2]))
        if t == LEAF:
            seen += 1
            return replacements.get(seen-1, LEAF)
        return t

    return tuple(visit(t) for t in forest)


def recipients(forest):
    """An incoming hybrid arc can target b if its current parent is a
    nonroot branching vertex whose other child is not a reticulation.
    """
    allowed = []

    def visit(t, root=False, legal=False):
        if len(t) == 3:
            visit(t[1], legal=not root and t[2][0] == 0)
            visit(t[2], legal=not root and t[1][0] == 0)
        elif t == LEAF:
            allowed.append(legal)

    for i, t in enumerate(forest):
        visit(t, root=(i == 0))
    return [i for i, yes in enumerate(allowed) if yes]


def shapes(top):
    """Reverse all ordinary and reticulated cherry reductions.

    Each reduction decreases the leaf count or the reticulation count.
    Every legal expansion at a represented shape is transported by any
    isomorphism, so one representative per forest code suffices.
    """
    previous = []
    for n in range(2, top+1):
        groups = [set() for _ in range(n-1)]
        if n == 2:
            groups[0].add((branch(LEAF, LEAF),))
        for r, group in enumerate(previous):
            for g in group:
                for a in range(n-1):
                    h = replace(g, {a: branch(LEAF, LEAF)})
                    groups[r].add(canonical(h))
        for r, group in enumerate(groups[:-1]):
            token = (r+1,)
            for g in group:
                for b in recipients(g):
                    for a in range(n):
                        if a != b:
                            h = replace(g, {a: branch(LEAF, token), b: token}) + (LEAF,)
                            groups[r+1].add(canonical(h))
        yield n, groups
        previous = groups


@cache
def positions(n):
    pairs = tuple(combinations(range(n), 2))
    return pairs, tuple(tuple(j for j, pair in enumerate(pairs) if i in pair) for i in range(n))


def parent_lists(forest, n):
    """Vertices start with leaves, then reticulations, then branch vertices."""
    r = len(forest)-1
    parents = [[] for _ in range(n+r)]
    leaves = iter(range(n))

    def read(t):
        if t == LEAF:
            return next(leaves)
        if len(t) == 1:
            return n+t[0]-1
        v = len(parents)
        parents.append([])
        for child in t[1:]:
            parents[read(child)].append(v)
        return v

    root = read(forest[0])
    for i, t in enumerate(forest[1:]):
        parents[read(t)].append(n+i)
    assert next(leaves, None) is None and len(parents) == 2*n+2*r-1
    children = [[] for _ in parents]
    for v, p in enumerate(parents):
        assert len(p) == len(set(p)) == (0 if v == root else 2 if n <= v < n+r else 1)
        for u in p:
            children[u].append(v)
    for v, c in enumerate(children):
        assert len(c) == (0 if v < n else 1 if v < n+r else 2)
        assert not c or any(len(parents[w]) == 1 for w in c)
    assert all(len(parents[w]) == 1 for w in children[root])
    done = {root}
    while len(done) < len(parents):
        ready = {v for v, p in enumerate(parents) if v not in done and all(u in done for u in p)}
        assert ready
        done.update(ready)
    return root, parents


def profile(forest, n):
    """Integer coefficients of 2^(n-2) times the pair means."""
    r = len(forest)-1
    assert r <= n-2
    root, sources = parent_lists(forest, n)
    pairs, _ = positions(n)
    # There are 2n+2r-2 edges after resolution. Each edge is indexed
    # by its child, so XOR of path masks leaves exactly the pair path.
    rows = [[0]*(4*n-5) for _ in pairs]
    for parent in product(*(p or [None] for p in sources)):
        paths = []
        for v in range(n):
            mask = 0
            while v != root:
                assert not (mask >> v) & 1
                mask |= 1 << v
                v = parent[v]
            paths.append(mask)
        for row, (i, j) in zip(rows, pairs, strict=True):
            row[(paths[i] ^ paths[j]).bit_count()] += 1 << (n-2-r)
    assert all(sum(row) == 1 << (n-2) and not any(row[:2]) for row in rows)
    assert any(max(row) == 1 << (n-2) for row in rows)
    # Each coefficient is bounded by 2^(n-2), so a byte suffices here.
    return tuple(map(bytes, rows))


# Integer polynomials have coefficients in increasing order of degree.
def trim(p):
    a = list(p)
    while a and not a[-1]:
        a.pop()
    return tuple(a)


def simplify(row):
    content = gcd(*row)
    return tuple(v//content for v in row) if content > 1 else tuple(row)


def interior(p):
    """Remove content and factors X and 1-X, preserving interior zeros."""
    p = trim(p)
    if not p:
        return ()
    i = 0
    while not p[i]:
        i += 1
    p = p[i:]
    while sum(p) == 0:
        a, s = [], 0
        for c in p[:-1]:
            s += c
            a.append(s)
        p = tuple(a)
    return simplify(p)


def common(p, q):
    """Integer pseudo-remainders preserve all common roots in (0,1)."""
    while q:
        while len(p) >= len(q):
            gap = len(p)-len(q)
            lead = p[-1]
            p = trim(q[-1]*a - (lead*q[i-gap] if i >= gap else 0)
                     for i, a in enumerate(p))
        p, q = q, interior(p)
    return p


def variations(p, x=0, k=0):
    """Descartes bound in (x/2^k, (x+1)/2^k).

    For m = deg p, count sign changes of the coefficients of
    (2^k (1+t))^m p((x+(x+1)t)/(2^k (1+t))). First shift by x
    in the scaled coordinates, then substitute t/(1+t).
    """
    m = len(p)-1
    a = [v << (k*(m-i)) for i, v in enumerate(p)]
    if x:
        a = [sum(comb(j, i)*a[j]*x**(j-i) for j in range(i, m+1)) for i in range(m+1)]
    c = [sum(a[j]*comb(m-j, i-j) for j in range(i+1)) for i in range(m+1)]
    signs = [v > 0 for v in c if v]
    return sum(a != b for a, b in zip(signs, signs[1:]))


def value(p, x, k):
    """Numerator at x/2^k with denominator 2^(k deg p)."""
    c = 0
    for i, a in enumerate(reversed(p)):
        c = c*x + (a << (k*i))
    return c


BITS = 29


@cache
def roots(p):
    """Find every interior root, requiring all to be simple.

    At depth BITS, even codes denote grid points, odd codes open grid
    cells. A code collision is checked algebraically before it is used.
    An unresolved interval or repeated root stops the certificate.
    """
    assert p
    events = []

    def exact(x, k):
        derivative = tuple(j*a for j, a in enumerate(p) if j)
        assert value(derivative, x, k)
        events.append(x << (BITS+1-k))

    def visit(x, k):
        v = variations(p, x, k)
        if v == 0:
            return
        left, right = value(p, x, k), value(p, x+1, k)
        if v > 1 or not left or not right:
            assert k < BITS
            visit(2*x, k+1)
            if not value(p, 2*x+1, k+1):
                exact(2*x+1, k+1)
            visit(2*x+1, k+1)
            return
        assert left*right < 0
        while k < BITS:
            x *= 2
            k += 1
            mid = value(p, x+1, k)
            if not mid:
                exact(x+1, k)
                return
            if left*mid > 0:
                x += 1
                left = mid
        events.append(2*x+1)

    visit(0, 0)
    assert events == sorted(set(events))
    return tuple(events)


@lru_cache(maxsize=32768)
def crossing(a, b):
    p = interior(tuple(x-y for x, y in zip(a, b, strict=True)))
    return roots(p), p


@cache
def together(p, q, key):
    return key in roots(common(p, q))


def weak_orders(profiles):
    """Ranks of every pair on each open interval and at every crossing."""
    # Coefficient order is the order just to the right of zero.
    distinct = sorted(set(profiles))
    index = {p: i for i, p in enumerate(distinct)}
    ids = tuple(index[p] for p in profiles)
    pending = defaultdict(list)
    for i, j in combinations(range(len(distinct)), 2):
        events, p = crossing(distinct[i], distinct[j])
        for key in events:
            group = pending[key]
            # Equal grid codes must designate the same algebraic root.
            assert not group or together(group[0][2], p, key)
            group.append((i, j, p))

    order = list(range(len(distinct)))

    def ranks(ties):
        rank = [0]*len(order)
        for a, v in enumerate(order[1:], 1):
            rank[v] = rank[order[a-1]] + (a not in ties)
        return tuple(rank[v] for v in ids)

    yield ranks(())
    for key in sorted(pending):
        links = set()
        for i, j, _ in pending[key]:
            a, b = sorted((order.index(i), order.index(j)))
            links.update(range(a+1, b+1))
        yield ranks(links)
        # Every two distinct polynomials in a tied block cross at this
        # point. Simple roots reverse the order within each such block.
        start, count = 0, 0
        for pos in range(1, len(order)+1):
            if pos not in links:
                if pos-start > 1:
                    order[start:pos] = reversed(order[start:pos])
                    count += comb(pos-start, 2)
                start = pos
        assert count == len(pending[key])
        yield ranks(())

@cache
def reindexings(n, blocks):
    pairs, _ = positions(n)
    location = {p: i for i, p in enumerate(pairs)}
    result = []
    for pieces in product(*(permutations(group) for group in blocks)):
        order = sum(pieces, ())
        idx = tuple(location[tuple(sorted((order[i], order[j])))] for i, j in pairs)
        result.append((order, idx))
    return result


def placements(n, ranks):
    """Sort leaves by the multiset of their incident pair ranks.
    Any matching labelling uses the same row order up to permutations
    within equal rows. Include all such permutations on each side.
    """
    _, incident = positions(n)
    keys = [tuple(sorted(ranks[j] for j in row)) for row in incident]
    key = keys.__getitem__
    blocks = tuple(tuple(group) for _, group in groupby(sorted(range(n), key=key), key=key))
    return reindexings(n, blocks)


@lru_cache(maxsize=64)
def named(g, order):
    names = {v: (-i-1,) for i, v in enumerate(order)}
    return canonical(replace(g, names))


def multiply(p, q):
    out = [0]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        if x:
            for j, y in enumerate(q):
                out[i+j] += x*y
    return tuple(out)


def separate(F, G):
    """Exclude equality F(x)=G(y) by polynomial relations of degree at most two.

    Every row [A | B] denotes A(x) = B(y), a necessary equality. Linear
    combinations preserve this property. Rows with zero left part give
    common-root conditions on y alone. A zero Descartes bound suffices.
    """
    pairs = [(tuple(p), tuple(q)) for p, q in dict.fromkeys(zip(F, G, strict=True))]
    width = 2*len(F[0])-1

    def equations():
        yield from pairs
        for (p, q), (r, s) in combinations_with_replacement(pairs, 2):
            yield multiply(p, r), multiply(q, s)

    basis, constraint = {}, ()
    for p, q in equations():
        pad = (0,)*(width-len(p))
        row = simplify(p + pad + q + pad)
        for i in range(width):
            if row[i]:
                if i not in basis:
                    basis[i] = row
                    break
                b = basis[i]
                row = simplify([b[i]*x - row[i]*y for x, y in zip(row, b, strict=True)])
        else:
            p = interior(row[width:])
            if p:
                constraint = common(constraint, p)
                if constraint and not variations(constraint):
                    return True
    return False


def check(n, groups):
    assert len(groups) == n-1 and all(groups)
    bins = defaultdict(list)
    labelled = [0]*len(groups)
    orders = 0
    for r, group in enumerate(groups):
        for g in sorted(group):
            profile_g = profile(g, n)
            aligned = {}
            for k, ranks in enumerate(weak_orders(profile_g)):
                orders += 1
                reference, stabilizer = None, 0
                for order, idx in placements(n, ranks):
                    colours = bytes(ranks[i] for i in idx)
                    if order not in aligned:
                        aligned[order] = (tuple(profile_g[i] for i in idx), g, order)
                    F = aligned[order][0]
                    if k == 0:
                        # Near zero the rank cells are the equal polynomials.
                        # Orders giving the first profile count its symmetries.
                        if reference is None:
                            reference = F
                        stabilizer += (F == reference)
                    bucket = bins[colours]
                    for G, h, permutation in bucket:
                        if F == G:
                            assert named(g, order) == named(h, permutation)
                            break
                    else:
                        bucket.append(aligned[order])
                if k == 0:
                    assert stabilizer and not factorial(n) % stabilizer
                    labelled[r] += factorial(n)//stabilizer

    # Each bucket contains every alignment yielding this labelled rank vector,
    # with identical polynomial profiles identified only after checking the DAG.
    candidates = set()
    for bucket in bins.values():
        for (F, g, u), (G, h, v) in combinations(bucket, 2):
            a, b = sorted((F, G))
            if (a, b) not in candidates:
                assert separate(a, b), (n, g, u, h, v)
                candidates.add((a, b))
    print(f"PASS n={n} shapes={[len(group) for group in groups]} labelled={labelled} "
          f"orders={orders} comparisons={len(candidates)}", flush=True)
    return labelled


def controls():
    # Roots at 1/4 and 2/3 test a grid point and an open grid cell.
    assert roots((2, -11, 12)) == (1 << (BITS-1), 2*((2 << BITS)//3)+1)

    # Synthetic length arrays agree at x=1/4 and y=1/2. An elimination
    # procedure must preserve this coincidence in either direction.
    def counts(ds):
        return tuple(ds.count(i) for i in range(13))

    F = (counts([5]*5), counts([3, 5, 5, 5, 5]), counts([2]*5))
    G = (counts([8, 12, 12, 12, 12]), counts([8]*5), counts([4]*5))
    assert all(value(f, 1, 2) == value(g, 1, 1) << 12 for f, g in zip(F, G, strict=True))
    assert not separate(F, G) and not separate(G, F)
    assert not separate(F, F)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions to run the certificate.")
    controls()
    for n, groups in shapes(6):
        check(n, groups)


if __name__ == "__main__":
    main()
