"""Joint rooted binary network and switched backbone search on small inputs."""

from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import prod

from joint_gall import triples_with_counts
from unit_tail import UNIT


def networks(n, r):
    """Generate parent sets, numbered topologically with the n taxa last.

    Vertex 0 is the branching root. Internal vertex names are irrelevant.
    The enumeration permits different internal orders of a topology.
    """
    if not isinstance(n, int) or not isinstance(r, int) or n < 2 or r < 0:
        raise ValueError("at least two taxa and a nonnegative rank are required")
    start = n + 2*r - 1
    for hybrid_slots in combinations(range(1, start), r):
        hybrids = set(hybrid_slots)
        slots = [1 if v in hybrids else 2 for v in range(start)] + [0]*n
        parents = [()]

        def extend(v):
            if v == start+n:
                assert not any(slots)
                yield tuple(parents)
                return
            free = [u for u in range(v) if slots[u]]
            for incoming in combinations(free, 2 if v in hybrids else 1):
                for u in incoming:
                    slots[u] -= 1
                parents.append(incoming)
                yield from extend(v+1)
                parents.pop()
                for u in incoming:
                    slots[u] += 1

        yield from extend(1)


def switchings(parents):
    """Yield each spanning parent selection, with the root its own sentinel."""
    yield from product((0,), *parents[1:])


def displayed_clusters(select, taxa):
    """Label clusters of a switching after pruning and series suppression."""
    labels = [set() for _ in select]
    for i, x in enumerate(taxa, len(select)-len(taxa)):
        labels[i].add(x)
    for v in reversed(range(1, len(select))):
        labels[select[v]].update(labels[v])
    return frozenset(frozenset(s) for s in labels if s)


def _fraction(p):
    p = F(p)
    if not 0 <= p <= 1:
        raise ValueError("probability outside [0,1]")
    return p


def triplet_kernel(parents, inheritance, tail=UNIT):
    """Return exact outgroup distributions indexed by ordered vertex triples.

    parents comes from networks. At a hybrid, inheritance[v] is the chance
    of choosing the first listed parent independently for each lineage.
    tail may be UNIT, a common rational or a map keyed by (parent, child).
    """
    if not parents or parents[0] or any(
            len(row) not in (1, 2) or len(set(row)) != len(row)
            or any(not 0 <= u < v for u in row)
            for v, row in enumerate(parents[1:], 1)):
        raise ValueError("expected simple parent sets in topological order")
    if set(inheritance) != {v for v, row in enumerate(parents) if len(row) == 2}:
        raise ValueError("provide an inheritance parameter at each hybrid")
    p = {v: _fraction(g) for v, g in inheritance.items()}
    tails = {(u,v): _fraction(tail[u,v]) if hasattr(tail, "keys")
             else UNIT if tail is UNIT else _fraction(tail)
             for v, row in enumerate(parents) for u in row}
    third = F(1, 3)

    @cache
    def solve(state):
        v = max(state)
        if not v:
            return third, third, third
        here = tuple(i for i, vertex in enumerate(state) if v == vertex)
        score = [F(0)]*3
        for assignment in product(parents[v], repeat=len(here)):
            nxt = list(state)
            weight = F(1)
            for i, u in zip(here, assignment):
                nxt[i] = u
                if v in p:
                    weight *= p[v] if u == parents[v][0] else 1 - p[v]
            if not weight:
                continue
            values = solve(tuple(nxt))
            for u in set(assignment):
                number = assignment.count(u)
                if number < 2:
                    continue
                if number == 3:
                    hit = (third, third, third)
                    survive = tails[u,v]**3
                else:
                    pair = {i for i, parent in zip(here, assignment) if parent == u}
                    hit = tuple(int(i not in pair) for i in range(3))
                    survive = tails[u,v]
                values = tuple((1-survive)*h + survive*x for h, x in zip(hit, values))
            for i, x in enumerate(values):
                score[i] += weight*x
        return tuple(score)

    def evaluate(state):
        state = tuple(state)
        if len(state) != 3 or any(not 0 <= x < len(parents) for x in state):
            raise ValueError("expected three vertex indices")
        return solve(state)

    return evaluate


def joint_search(taxa, counts, rank, grid, smoothing=0, tail=UNIT, allowed=None):
    """Return (score, parent sets, switching, inheritance) or None if infeasible.

    The grid includes both orientations of each inheritance value.
    The optional Boolean callback allowed(parents, selection, inheritance)
    can test constraints on both the graph and the switched backbone.
    Use rational input for exact rational parameters. The default tail
    evaluates coalescent unit edges by exact polynomial comparison.
    """
    taxa = tuple(taxa)
    if len(taxa) != len(set(taxa)) or len(taxa) < 3:
        raise ValueError("at least three distinct taxa are required")
    eps = _fraction(smoothing)
    grid = tuple(map(_fraction, grid))
    grid = tuple(dict.fromkeys((*grid, *(1-p for p in grid))))
    if not grid and rank:
        raise ValueError("nonempty inheritance grid required")
    triples_with_counts(taxa, counts)
    best = None
    for parents in networks(len(taxa), rank):
        hybrids = [v for v, row in enumerate(parents) if len(row) == 2]
        tips = dict(zip(taxa, range(len(parents)-len(taxa), len(parents))))
        for g in product(grid, repeat=rank):
            inheritance = dict(zip(hybrids, g))
            choice = next((sel for sel in switchings(parents)
                           if allowed is None or allowed(parents, sel, inheritance)), None)
            if choice is None:
                continue
            evaluate = triplet_kernel(parents, inheritance, tail)
            score = F(1)
            for triple, row in counts.items():
                dist = evaluate(tuple(tips[x] for x in triple))
                score *= prod((eps/3 + (1-eps)*p)**row.get(x, 0)
                              for x, p in zip(triple, dist))
            if best is None or score > best[0]:
                best = score, parents, choice, inheritance
    return best
