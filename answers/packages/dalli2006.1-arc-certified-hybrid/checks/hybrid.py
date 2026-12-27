"""Certified profile merging and a progressive hybrid driver."""

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product

from pairwise import align_pair
from radicals import RealScore, ZERO, sqrt_rational


@dataclass(frozen=True)
class Arc:
    first: tuple[int, int]
    last: tuple[int, int]
    weight: Fraction


@dataclass(frozen=True)
class Profile:
    rows: tuple[int, ...]
    columns: tuple


@dataclass(frozen=True)
class Grid:
    matches: tuple
    # Each pair has the extension and additional opening cost of consuming a column.
    left_gaps: tuple
    right_gaps: tuple
    free_ends: bool = False


@dataclass(frozen=True)
class Path:
    score: RealScore
    moves: tuple


def merge_grid(rows, left, right, *, alpha=1, gap_open=1, gap_extend=1,
               substitution=None, use_unpaired=True, free_ends=False):
    """StrAl sequence/structure match formula with occupancy-scaled affine gaps."""
    alpha, gap_open, gap_extend = map(Fraction, (alpha, gap_open, gap_extend))
    if min(alpha, gap_open, gap_extend) < 0:
        raise ValueError("structure and gap parameters must be nonnegative")
    vectors = [row.condensed() for row in rows]
    matches = []
    for a in left.columns:
        cells = []
        for b in right.columns:
            total = ZERO
            for (r,i), (s,j) in product(a,b):
                pa, ma, ua = vectors[r][i]
                pb, mb, ub = vectors[s][j]
                structure = sqrt_rational(pa*pb) + sqrt_rational(ma*mb)
                x, y = rows[r].sequence[i], rows[s].sequence[j]
                subst = substitution.get((x,y), 0) if substitution is not None else int(x == y)
                sequence = sqrt_rational(ua*ub) if use_unpaired else RealScore.rational(1)
                total = total + structure.scale(alpha) + sequence.scale(subst)
            cells.append(total)
        matches.append(tuple(cells))
    return Grid(tuple(matches),
                tuple((len(left.rows)*gap_extend, len(col)*gap_open) for col in left.columns),
                tuple((len(right.rows)*gap_extend, len(col)*gap_open) for col in right.columns),
                free_ends)


def anchor_arcs(rows, left, right, pairwise):
    """Map conserved pairwise arcs to profile match cells, combining duplicates."""
    loc_left = {residue: i+1 for i, col in enumerate(left.columns) for residue in col}
    loc_right = {residue: j+1 for j, col in enumerate(right.columns) for residue in col}
    shares = {}
    for a, b in product(left.rows, right.rows):
        x, y = sorted((a,b))
        for i,h,j,k in pairwise[x,y].arcs:
            weight = rows[x].pairs[i,h] * rows[y].pairs[j,k]
            head, tail = ((i,j),(h,k)) if a == x else ((j,i),(k,h))
            endpoints = ((loc_left[a,head[0]],loc_right[b,head[1]]),
                         (loc_left[a,tail[0]],loc_right[b,tail[1]]))
            shares[endpoints] = shares.get(endpoints, 0) + weight
    return tuple(Arc(first, last, w) for (first,last),w in sorted(shares.items()))


def optimize(grid, arcs=(), *, lam=0, endpoint=False):
    """Optimize the exact arc objective or its additive endpoint upper bound."""
    arcs = tuple(arcs)
    lam = Fraction(lam)
    n, m = len(grid.left_gaps), len(grid.right_gaps)
    if lam < 0 or any(not (1 <= a.first[0] < a.last[0] <= n and
                           1 <= a.first[1] < a.last[1] <= m and a.weight >= 0) for a in arcs):
        raise ValueError("arcs require increasing locations and nonnegative weights")
    starts, ends, retiring, endpoint_weight = {}, {}, {}, {}
    if lam:
        for aid, arc in enumerate(arcs):
            starts.setdefault(arc.first, set()).add(aid)
            ends.setdefault(arc.last, set()).add(aid)
            retiring.setdefault(arc.last[0], set()).add(aid)
            for cell in (arc.first, arc.last):
                endpoint_weight[cell] = endpoint_weight.get(cell, 0) + arc.weight
    empty = frozenset()
    initial = (0, empty)
    scores = {(0,0): {initial: ZERO}}
    trace = {}
    for i, j in product(range(n+1), range(m+1)):
        for (previous, live), score in scores.get((i,j), {}).items():
            for move, di, dj in ((0,1,1),(1,1,0),(2,0,1)):
                u, v = i+di, j+dj
                if u > n or v > m:
                    continue
                live_new = live if endpoint or not di else live - retiring.get(u, empty)
                if move == 0:
                    addition = grid.matches[i][j]
                    if endpoint:
                        bonus = lam * endpoint_weight.get((u,v), 0)/2
                    else:
                        bonus = lam * sum(arcs[a].weight for a in live & ends.get((u,v), empty))
                        live_new = live_new | starts.get((u,v), empty)
                else:
                    extension, opening = grid.left_gaps[i] if move == 1 else grid.right_gaps[j]
                    if grid.free_ends and ((move == 1 and j in (0,m)) or (move == 2 and i in (0,n))):
                        extension = opening = 0
                    addition = RealScore.rational(-extension - (opening if move != previous else 0))
                    bonus = 0
                total = score + addition + RealScore.rational(bonus)
                key = move, live_new
                cell = scores.setdefault((u,v), {})
                if key not in cell or cell[key] < total:
                    cell[key] = total
                    trace[u,v,key] = (i,j,(previous,live))
    key, score = max(scores[n,m].items(), key=lambda item: item[1])
    moves = []
    coordinate = (n,m)
    while coordinate != (0,0):
        moves.append(key[0])
        i,j,key = trace[coordinate[0],coordinate[1],key]
        coordinate = i,j
    return Path(score, tuple(reversed(moves)))


def arc_counts(moves, arcs):
    arcs = tuple(arcs)
    i = j = 0
    selected = set()
    for move in moves:
        i += move != 2
        j += move != 1
        if move == 0:
            selected.add((i,j))
    both = sum(a.weight for a in arcs if a.first in selected and a.last in selected)
    half = sum(a.weight for a in arcs if (a.first in selected) != (a.last in selected))
    return both, half


def certificate(grid, arcs, lam):
    arcs = tuple(arcs)
    optimistic = optimize(grid, arcs, lam=lam, endpoint=True)
    intact, partial = arc_counts(optimistic.moves, arcs)
    lower = optimistic.score - RealScore.rational(Fraction(lam)*partial/2)
    return optimistic, lower, intact


def arc_width(arcs):
    changes = {}
    for arc in arcs:
        changes[arc.first[0]] = changes.get(arc.first[0],0) + 1
        changes[arc.last[0]] = changes.get(arc.last[0],0) - 1
    width = current = 0
    for row in sorted(changes):
        current += changes[row]
        width = max(width,current)
    return width


def combine(left, right, moves):
    i = j = 0
    columns = []
    for move in moves:
        x = left.columns[i] if move != 2 else ()
        y = right.columns[j] if move != 1 else ()
        columns.append(tuple(sorted(x+y)))
        i += move != 2
        j += move != 1
    return Profile(tuple(sorted(left.rows+right.rows)), tuple(columns))


def guide_merge(clusters, pairs):
    """Choose a UPGMA merge using the mean full-pair score in log units."""
    best = None
    for i,j in combinations(range(len(clusters)),2):
        factor = Fraction(1)
        left, right = clusters[i], clusters[j]
        count = len(left.rows)*len(right.rows)
        for a,b in product(left.rows,right.rows):
            factor *= pairs[tuple(sorted((a,b)))].factor
        # All pair exponents use the same scale, so powers compare mean log scores.
        if best is None or factor ** best[1] > best[0] ** count:
            best = factor,count,i,j
    return best[2:]


def progressive(rows, lam=1, width_limit=8, pair_options=None, profile_options=None):
    if not rows:
        raise ValueError("at least one input row is required")
    pairwise = {(i,j): align_pair(rows[i],rows[j], **(pair_options or {}))
                for i,j in combinations(range(len(rows)),2)}
    parts = [Profile((i,),tuple(((i,k),) for k in range(len(row.sequence))))
             for i,row in enumerate(rows)]
    report = []
    while len(parts) > 1:
        i,j = guide_merge(parts,pairwise)
        left,right = parts[i],parts[j]
        grid = merge_grid(rows,left,right,**(profile_options or {}))
        arcs = anchor_arcs(rows,left,right,pairwise)
        optimistic, lower, _ = certificate(grid,arcs,lam)
        width = arc_width(arcs)
        exact = lower == optimistic.score
        if exact:
            choice = optimistic
        elif width <= width_limit:
            choice = optimize(grid,arcs,lam=lam)
            lower = choice.score
            exact = True
        else:
            choice = optimistic
        upper = lower if exact else optimistic.score
        report.append((left.rows,right.rows,width,lower,upper))
        new_part = combine(left,right,choice.moves)
        parts = [part for k,part in enumerate(parts) if k not in (i,j)] + [new_part]
    return parts[0], report
