"""Budgeted minimum cuts for two unrooted binary trees."""
from functools import cache
from math import inf

from trees import spans


def one_cut(t, u):
    for part in t.sides & u.sides:
        if (t.restrict(part) == u.restrict(part) and
                t.restrict(t.leaves-part) == u.restrict(t.leaves-part)):
            return True
    return False


def separate(tree, block, e, budget):
    """Generate a splitting core lazily. A terminal split costs one cut."""
    if budget < 1:
        return
    t = tree.restrict(block)
    left, right = block & e, block - e
    assert left and right
    if left in t.sides:
        yield left, right
        return
    a, b = next((a, b) for a in t.sides if a <= left
                for b in t.sides if b <= right and (a | b) in t.sides)
    for cut in (a, b):
        for parts in separate(tree, block - cut, e, budget-1):
            yield (cut,) + parts


def choose(t, u):
    """Check both orientations before any hard three-arm branch."""
    def choices():
        for a, b in ((t, u), (u, t)):
            for cherry in a.cherries():
                arms = b.arms(cherry)
                rank = 0 if len(arms) != 3 else 1 if sum(len(g) == 1 for g in arms) >= 2 else 2
                yield rank, a, b, cherry, arms
    return min(choices(), key=lambda row: row[0])


def shorten(u, cherry, arms):
    """Discard a singleton alternative by moving its attachment to an endpoint."""
    c = next(g for g in arms if len(g) == 1 and
             any((g | {x}) in u.sides for x in cherry))
    d = next(g for g in arms if len(g) == 1 and g != c)
    return tuple(g for g in arms if g != d)


def separator(t, cherry, keep, rest):
    """Detect an arm across the route from the cherry to the retained arm."""
    return next(((block, e) for block in rest for e in t.sides
                 if e.isdisjoint(cherry) and keep <= e and spans(block, e)), None)


def minimum(t, u, budget=None):
    if t.leaves != u.leaves:
        raise ValueError("Both trees must have the same labels")
    if budget is None:
        budget = len(t.leaves) - 1

    def disjoint(pairs, k):
        use, jobs = 0, []
        for a, b in pairs:
            if a != b:
                if one_cut(a, b):
                    use += 1
                else:
                    jobs.append((a, b))
        if use + 2*len(jobs) > k:
            return inf
        allowance = k - use - 2*(len(jobs)-1)
        value = use + sum(pair(a, b, allowance) for a, b in jobs)
        return value if value <= k else inf

    def forest(a, b, groups, k):
        if k < 0:
            return inf
        cross = a.overlap(groups)
        if cross is None:
            return disjoint([(a.restrict(g), b.restrict(g)) for g in groups], k)
        i, j, e = cross
        return min(split(a, b, groups, i, e, k), split(a, b, groups, j, e, k))

    def split(a, b, groups, i, e, k):
        best = inf
        for parts in separate(b, groups[i], e, k):
            m = len(parts) - 1
            updated = groups[:i] + parts + groups[i+1:]
            best = min(best, m + forest(a, b, updated, k-m))
        return best

    @cache
    def pair(a, b, k):
        if k < 0:
            return inf
        if a == b:
            return 0
        if not k:
            return inf
        common = a.sides & b.sides
        cherry = next((g for g in common if len(g) == 2), None)
        if cherry:
            ys = a.leaves - {min(cherry)}
            return pair(a.restrict(ys), b.restrict(ys), k)
        side = next((g for g in common if 1 < len(g) < len(a.leaves)-1), None)
        if side:
            both = (side, a.leaves - side)
            raw = [(a.restrict(g), b.restrict(g)) for g in both]
            without = 1 + disjoint(raw, k-1)
            if any(x == y for x, y in raw):
                return without
            marked = [g | {min(a.leaves - g)} for g in both]
            return min(without, disjoint([(a.restrict(g), b.restrict(g)) for g in marked], k))

        rank, a, b, cherry, arms = choose(a, b)
        n = len(arms)
        assert n >= 2
        best = inf
        if n > 2:
            for x in cherry:
                ys = a.leaves - {x}
                best = min(best, 1 + pair(a.restrict(ys), b.restrict(ys), k-1))
        if n-1 > k:
            return best
        cross = a.overlap(arms) if rank == 2 else None
        for g in shorten(b, cherry, arms) if rank == 1 else arms:
            others = tuple(h for h in arms if h != g)
            groups = tuple(h | cherry if g == h else h for h in arms)
            depth = k - (n-1)
            if cross:
                i, j, e = cross
                value = min(split(a, b, groups, i, e, depth),
                            split(a, b, groups, j, e, depth))
            elif rank == 2 and (s := separator(a, cherry, g, others)):
                block, e = s
                value = split(a, b, groups, groups.index(block), e, depth)
            else:
                value = forest(a, b, groups, depth)
            best = min(best, n-1 + value)
        return best

    answer = pair(t, u, budget)
    pair.cache_clear()
    return answer
