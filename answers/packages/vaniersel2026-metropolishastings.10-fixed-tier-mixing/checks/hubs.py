"""Relocate marked reticulations to pendant edges in disjoint label blocks."""

from random import Random

from local_walk import RETIC, TREE, neighborhoods, simple_seed
from source_walk import HEAD, TAIL, horizontal, topological


def blocks(n, r):
    return [range(i*n // (2*r), (i+1)*n // (2*r)) for i in range(2*r)]


def safe_leaves(kinds, arcs, crosses):
    """Keep leaves whose parent has both branches in the ordinary tree."""
    order = topological(kinds, arcs)
    _, children = neighborhoods(kinds, tuple(e for e in arcs if e not in crosses))
    live = {v for v, kind in enumerate(kinds) if kind[0] == 3}
    safe = set()
    for t in reversed(order):
        if any(c in live for c in children[t]):
            live.add(t)
        if len(children[t]) == 2 and all(c in live for c in children[t]):
            safe.update(c for c in children[t] if kinds[c][0] == 3)
    return safe


def verify_hub(kinds, arcs, assignment):
    parents, children = neighborhoods(kinds, arcs)
    for h, (a, b) in assignment.items():
        assert children[h] == [b]
        assert parents[a][0] in parents[h]


def route(kinds, arcs, rng):
    n = sum(kind[0] == 3 for kind in kinds)
    r = kinds.count(RETIC)
    assert r > 0 and n >= 8*r*r
    parents, children = neighborhoods(kinds, arcs)
    order = [h for h in reversed(topological(kinds, arcs)) if kinds[h] == RETIC]
    tails = {h: rng.choice(parents[h]) for h in order}
    safe = safe_leaves(kinds, arcs, {(t, h) for h, t in tails.items()})
    assert len(safe) >= n - 2*r
    pool = [[v for v in safe if kinds[v][1] in block] for block in blocks(n, r)]
    assignment = {}
    for mode in (HEAD, TAIL):
        for i, h in enumerate(order):
            possible = pool[i + (r if mode == HEAD else 0)]
            assert len(possible) * (8*r) >= n
            candidates = []
            for v in possible:
                cross = (tails[h], h)
                target = (parents[v][0], v)
                out = horizontal(kinds, arcs, mode, cross, target)
                assert out is not None, (mode, kinds, arcs, cross, target)
                t = tails[h] if mode == TAIL else h
                if mode == TAIL:
                    p = parents[t][0]
                    c = next(z for z in children[t] if z != h)
                else:
                    p = next(z for z in parents[h] if z != tails[h])
                    c = children[h][0]
                inverse = horizontal(kinds, out, mode, cross, (p, c))
                assert inverse is not None and set(inverse) == set(arcs)
                candidates.append((v, out))
            v, out = rng.choice(candidates)
            if mode == HEAD:
                q = next(x for x in parents[h] if x != tails[h])
                t = h
                assignment[h] = None, v
            else:
                t = tails[h]
                q = parents[t][0]
                assignment[h] = v, assignment[h][1]
            for d in order:
                if d != h and tails[d] == t:
                    tails[d] = q
            arcs = out
            parents, children = neighborhoods(kinds, arcs)
            for d in order:
                assert tails[d] in parents[d]
            future = set().union(*pool) - {z for pair in assignment.values() for z in pair}
            current = safe_leaves(kinds, arcs, {(t, h) for h, t in tails.items()})
            assert future <= current
    verify_hub(kinds, arcs, assignment)
    return assignment, arcs


def inflate(kinds, arcs, rng):
    """Insert a caterpillar at a leaf while preserving an arbitrary reticulation core."""
    r = kinds.count(RETIC)
    current = sum(kind[0] == 3 for kind in kinds)
    n = 8*r*r + rng.randrange(2*r)
    leaf = kinds.index((3, rng.randrange(current)))
    stem = next((u, v) for u, v in arcs if v == leaf)
    out = [e for e in arcs if e != stem]
    p = stem[0]
    labels = list(range(n))
    rng.shuffle(labels)
    expanded = [(3, labels[k[1]]) if k[0] == 3 else k for k in kinds]
    for i in range(current, n):
        t = len(expanded)
        expanded.extend([TREE, (3, labels[i])])
        out.extend([(p, t), (t, t+1)])
        p = t
    out.append((p, leaf))
    return tuple(expanded), tuple(out)


def check_slots(tiers):
    rng = Random(659057)
    checked = 0
    for ranks in tiers.values():
        for states in ranks[1:]:
            for kinds, arcs in states.values():
                route(*inflate(kinds, arcs, rng), rng)
                checked += 1
    for rank in range(1, 7):
        for n in (8*rank*rank, 8*rank*rank+2*rank-1):
            route(*simple_seed(n, rank), rng)
            checked += 1
    return checked
