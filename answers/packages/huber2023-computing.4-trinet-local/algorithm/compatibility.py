def pair(s, h=()):
    return frozenset(s), frozenset(h)


def below(a, b):
    s, h = a
    t, k = b
    return a != b and (s | h <= t or s | h <= k or (s < t and h == k and bool(h)))


def pair_ok(a, b):
    s, h = a
    t, k = b
    return sum((below(a, b), below(b, a), not ((s | h) & (t | k)),
                not (s & t) and h == k and bool(h))) == 1


def forbidden(a, b, c):
    s, h = a
    t, k = b
    u, l = c
    return h == k == l and bool(h) and not (s & t) and (s | t <= u or not ((s | t) & u))


def compatible(taxa, system):
    taxa = frozenset(taxa)
    if pair(taxa) not in system or any(pair([x]) not in system for x in taxa):
        return False
    for a in system:
        s, h = a
        if not s or s & h or not (s | h <= taxa):
            return False
        if h and pair(h) not in system:
            return False
    if any(not pair_ok(a, b) for a in system for b in system if a != b):
        return False
    return not any(forbidden(a, b, c) for a in system for b in system for c in system)
