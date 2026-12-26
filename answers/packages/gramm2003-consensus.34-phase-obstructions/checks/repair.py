"""Exact deletion and phasing for finite ternary matrices, using row obstructions."""
from itertools import chain, combinations, product


def phases(row):
    """Each unordered resolution once, with the first heterozygous site set to zero."""
    sites = [index for index, value in enumerate(row) if value == 2]
    for tail in product((0, 1), repeat=max(0, len(sites) - 1)):
        first = list(row)
        for index, value in zip(sites, (0, *tail)):
            first[index] = value
        second = [1 - a if g == 2 else a for a, g in zip(first, row)]
        yield tuple(first), tuple(second)


def scan(rows, kept, prescribed, rooted, width):
    """Return conflict owners or a resolution, for a fixed choice on the wide rows."""
    missing = {}
    for a, b in combinations(range(width), 2):
        owner = {(0, 0): None} if rooted else {}
        for r in kept:
            row = rows[r]
            if r in prescribed:
                pairs = [(h[a], h[b]) for h in prescribed[r]]
            elif row[a] == row[b] == 2:
                continue
            else:
                left = (0, 1) if row[a] == 2 else (row[a],)
                right = (0, 1) if row[b] == 2 else (row[b],)
                pairs = product(left, right)
            for gamete in pairs:
                owner.setdefault(gamete, r)
            if len(owner) == 4:
                return set(owner.values()) - {None}, None
        missing[a, b] = next(g for g in product((0, 1), repeat=2) if g not in owner)
    resolution = {}
    for r in kept:
        if r in prescribed:
            resolution[r] = prescribed[r]
            continue
        row = rows[r]
        sites = [j for j, value in enumerate(row) if value == 2]
        candidates = phases(row)
        if len(sites) == 2:
            a, b = sites
            forbidden = missing[a, b]
            resolution[r] = next(pair for pair in candidates
                                 if all((h[a], h[b]) != forbidden for h in pair))
        else:
            resolution[r] = next(candidates)
    return set(), resolution


def instance(rows, k):
    rows = tuple(tuple(row) for row in rows)
    width = len(rows[0]) if rows else 0
    if not isinstance(k, int) or k < 0 or any(
            len(row) != width or any(g not in (0, 1, 2) for g in row) for row in rows):
        raise ValueError("expected rectangular ternary rows and a nonnegative integer budget")
    return rows, width


def repair_plans(rows, k, rooted=True):
    """Enumerate normalized plans for wide rows and branch on fixed-plan conflicts."""
    rows, width = instance(rows, k)
    all_rows = frozenset(range(len(rows)))
    wide = [r for r in all_rows if rows[r].count(2) > 2]
    q = sum(rows[r].count(2) - 1 for r in wide)
    for tail in product((0, 1), repeat=q):
        bits = iter(tail)
        prescribed = {}
        for r in wide:
            choices = chain((0,), bits)
            first = tuple(next(choices) if g == 2 else g for g in rows[r])
            second = tuple(1 - b if g == 2 else g for g, b in zip(rows[r], first))
            prescribed[r] = first, second
        stack = [all_rows]
        while stack:
            kept = stack.pop()
            core, witness = scan(rows, kept, prescribed, rooted, width)
            if witness is not None:
                return all_rows - kept, witness
            if len(all_rows) - len(kept) < k:
                stack.extend(kept - {r} for r in sorted(core, reverse=True))
    return None


def overlap(rows):
    """Maximum number of distinct supports in a component sharing pairs of sites."""
    supports = {tuple(i for i, value in enumerate(row) if value == 2) for row in rows}
    neighbours = {s: set() for s in supports if len(s) >= 2}
    first = {}
    for support in neighbours:
        for pair in combinations(support, 2):
            other = first.setdefault(pair, support)
            neighbours[support].add(other)
            neighbours[other].add(support)
    unseen = set(neighbours)
    largest = 0
    while unseen:
        stack, size = [unseen.pop()], 0
        while stack:
            current = stack.pop()
            size += 1
            fresh = neighbours[current] & unseen
            unseen.difference_update(fresh)
            stack.extend(fresh)
        largest = max(largest, size)
    return largest


def resolve(rows, kept, rooted):
    """Solve the phase equations over GF(2). The low bit is the constant."""
    width = len(rows[0]) if rows else 0
    pivots = {}

    def constrain(mask):
        while mask > 1:
            high = mask.bit_length() - 1
            if high not in pivots:
                pivots[high] = mask
                return True
            mask ^= pivots[high]
        return mask == 0

    def phase(r, i):
        return 1 << (1 + width * r + i)

    for index, (i, j) in enumerate(combinations(range(width), 2)):
        pair = 1 << (1 + width * len(rows) + index)
        forced = {(0, 0)} if rooted else set()
        for r in kept:
            a, b = rows[r][i], rows[r][j]
            if a == b == 2:
                if not constrain(pair ^ phase(r, i) ^ phase(r, j)):
                    return None
            elif a == 2:
                forced.update(((0, b), (1, b)))
            elif b == 2:
                forced.update(((a, 0), (a, 1)))
            else:
                forced.add((a, b))
        # A complete diagonal forces its parity, even if the pair bit is unused.
        for d in (0, 1):
            if (0, d) in forced and (1, 1 ^ d) in forced and not constrain(pair ^ d):
                return None

    # Nonpivot variables are zero. Each pivot uses only lower variables.
    assignment = 1
    for high in sorted(pivots):
        if (pivots[high] & assignment).bit_count() % 2:
            assignment |= 1 << high
    result = {}
    for r in kept:
        first = tuple(int(bool(assignment & phase(r, j))) if x == 2 else x
                      for j, x in enumerate(rows[r]))
        second = tuple(1 - b if x == 2 else x for x, b in zip(rows[r], first))
        result[r] = first, second
    return result


def minimal_conflict(rows, kept, rooted):
    """Return an inclusion-minimal conflict given an infeasible restriction."""
    core = frozenset(kept)
    for r in sorted(kept):
        smaller = core - {r}
        if resolve(rows, smaller, rooted) is None:
            core = smaller
    return core


def repair(rows, k, rooted=True):
    """Return deleted indices and pairs on survivors, or None if k is insufficient."""
    rows, _ = instance(rows, k)
    all_rows = frozenset(range(len(rows)))
    stack = [all_rows]
    while stack:
        kept = stack.pop()
        assignment = resolve(rows, kept, rooted)
        if assignment is not None:
            return all_rows - kept, assignment
        if len(all_rows) - len(kept) < k:
            core = minimal_conflict(rows, kept, rooted)
            stack.extend(kept - {r} for r in sorted(core, reverse=True))
    return None
