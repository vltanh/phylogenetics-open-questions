"""Independent enumeration of structural pair solutions and hybrid merge paths."""

from fractions import Fraction as F
from itertools import combinations, product
from random import Random

from hybrid import (Arc, Grid, Profile, anchor_arcs, certificate, merge_grid,
                    optimize, progressive)
from pairwise import Row, align_pair
from radicals import RealScore, ZERO, sqrt_rational


def matchings(n, m):
    for length in range(min(n,m)+1):
        for xs, ys in product(combinations(range(n),length), combinations(range(m),length)):
            yield tuple(zip(xs,ys))


def compatible(arcs):
    for (a,b,_,_), (c,d,_,_) in combinations(arcs,2):
        if len({a,b,c,d}) != 4 or a < c < b < d or c < a < d < b:
            return False
    return True


def check_pairs():
    rng = Random(731)
    for _ in range(72):
        rows = []
        for _ in range(2):
            n = rng.randrange(1,5)
            labels = "".join(rng.choices("ACGU",k=n))
            edges = {p:F(1,8) for p in combinations(range(n),2) if rng.randrange(2)}
            rows.append(Row(labels,edges))
        a,b = rows
        theta = F(1,16)
        subst = {(x,y): F(1,2) if x == y else F(-1,2) for x,y in product("ACGU",repeat=2)}
        result = align_pair(a,b,threshold=theta,gap=F(-1,2),minimum_loop=0,unpaired=subst)
        assert result.scale == 2
        best = F(0)
        witnesses = []
        for matching in matchings(len(a.sequence),len(b.sequence)):
            mapped = dict(matching)
            choices = [(i,h,mapped[i],mapped[h]) for i,h in a.pairs
                       if i in mapped and h in mapped and (mapped[i],mapped[h]) in b.pairs]
            for length in range(len(choices)+1):
                for arcs in combinations(choices,length):
                    if not compatible(arcs):
                        continue
                    used = {position for i,h,_,_ in arcs for position in (i,h)}
                    run = len(a.sequence)+len(b.sequence)-2*len(matching)
                    exponent = -run + sum(1 if a.sequence[i] == b.sequence[j] else -1
                                          for i,j in matching if i not in used)
                    factor = F(2)**exponent
                    for i,h,j,k in arcs:
                        factor *= (a.pairs[i,h] * b.pairs[j,k] / theta**2)**2
                    if factor > best:
                        best, witnesses = factor, []
                    if factor == best:
                        witnesses.append((matching, frozenset(arcs)))
        assert result.factor == best
        assert (result.matches,frozenset(result.arcs)) in witnesses


def paths(n,m):
    if n == m == 0:
        yield ()
    if n and m:
        for path in paths(n-1,m-1):
            yield (0,*path)
    if n:
        for path in paths(n-1,m):
            yield (1,*path)
    if m:
        for path in paths(n,m-1):
            yield (2,*path)


def literal(grid, moves, arcs, lam):
    n,m = len(grid.left_gaps),len(grid.right_gaps)
    i = j = prev = 0
    score = ZERO
    hits = set()
    for move in moves:
        if move == 0:
            score = score + grid.matches[i][j]
            i += 1
            j += 1
            hits.add((i,j))
        elif move == 1:
            if not (grid.free_ends and j in (0,m)):
                extend, opening = grid.left_gaps[i]
                score = score - RealScore.rational(extend + (opening if prev != 1 else 0))
            i += 1
        else:
            if not (grid.free_ends and i in (0,n)):
                extend, opening = grid.right_gaps[j]
                score = score - RealScore.rational(extend + (opening if prev != 2 else 0))
            j += 1
        prev = move
    assert (i,j) == (n,m)
    intact = sum(a.weight for a in arcs if a.first in hits and a.last in hits)
    endpoint = sum(a.weight * ((a.first in hits) + (a.last in hits)) for a in arcs)
    return score + RealScore.rational(lam*intact), score + RealScore.rational(lam*endpoint/2)


def check_merges():
    rng = Random(191)
    counted = 0
    for _ in range(100):
        n,m = (rng.randrange(0,5),rng.randrange(0,5))
        matches = tuple(tuple(sqrt_rational(F(rng.randrange(0,10),5))
                              + RealScore.rational(rng.randrange(-1,3)) for _ in range(m))
                        for _ in range(n))
        grid = Grid(matches, tuple((rng.randrange(0,3),rng.randrange(0,3)) for _ in range(n)),
                    tuple((rng.randrange(0,3),rng.randrange(0,3)) for _ in range(m)),bool(rng.randrange(2)))
        potential = [Arc((i+1,j+1),(h+1,k+1),F(rng.randrange(1,7),3))
                     for (i,h),(j,k) in product(combinations(range(n),2),combinations(range(m),2))]
        rng.shuffle(potential)
        arcs = potential[:rng.randrange(0,9)]
        lam = F(rng.randrange(0,9),3)
        observed = [literal(grid,path,arcs,lam) for path in paths(n,m)]
        counted += len(observed)
        optimum = optimize(grid,arcs,lam=lam)
        optimistic, lower, _ = certificate(grid,arcs,lam)
        assert optimum.score == max(score for score,_ in observed)
        assert optimistic.score == max(bound for _,bound in observed)
        assert literal(grid,optimum.moves,arcs,lam)[0] == optimum.score
        assert literal(grid,optimistic.moves,arcs,lam)[0] == lower
        assert not optimum.score < lower
        assert not optimistic.score < optimum.score
    return counted


def rescue_example():
    rows = (Row("GAAAC",{(0,4):F(1,4)}),Row("GGAACU",{(1,5):F(1,4)}))
    left = Profile((0,),tuple(((0,i),) for i in range(5)))
    right = Profile((1,),tuple(((1,i),) for i in range(6)))
    trace = align_pair(*rows)
    assert trace.factor == 8
    assert trace.arcs == ((0,4,1,5),)
    arcs = anchor_arcs(rows,left,right,{(0,1):trace})
    grid = merge_grid(rows,left,right,use_unpaired=False)
    vector = optimize(grid)
    optimum, lower, intact = certificate(grid,arcs,16)
    assert vector.moves == (0,0,0,0,0,2)
    assert optimum.moves == (2,0,0,0,0,0)
    assert intact == F(1,16)
    assert lower == optimum.score == RealScore.rational(F(5,2))
    opts = [p for p in paths(5,6) if literal(grid,p,(),0)[0] == vector.score]
    assert opts == [vector.moves]

    alignment, certificates = progressive((*rows,rows[0]),lam=16,
                                           profile_options={"use_unpaired":False})
    for r,row in enumerate((*rows,rows[0])):
        recovered = tuple(p for col in alignment.columns for s,p in col if s == r)
        assert recovered == tuple(range(len(row.sequence)))
    assert len(certificates) == 2


def check_same_vectors():
    crossing_support = Row("GGAAAACC",{(0,6):F(1,2),(1,7):F(1,2)})
    nested_support = Row("GGAAAACC",{(0,7):F(1,2),(1,6):F(1,2)})
    assert crossing_support.condensed() == nested_support.condensed()
    assert align_pair(crossing_support,nested_support).factor == 16
    assert align_pair(nested_support,nested_support).factor == 4096


def separator_example():
    r = RealScore.rational
    grid = Grid(((ZERO,ZERO,ZERO),(ZERO,r(4),ZERO),(ZERO,ZERO,ZERO)),
                ((0,0),)*3,((0,0),)*3)
    arcs = (Arc((1,2),(3,3),F(6)),)
    candidate, lower, _ = certificate(grid,arcs,1)
    assert lower == r(4) and candidate.score == r(7)
    assert optimize(grid,arcs,lam=1).score == r(6)


def check_matrix_and_arc_inputs():
    probabilities = {(0, 1): F(0), (0, 2): F(1, 5)}
    row = Row("ACG", probabilities)
    assert tuple(row.pairs) == ((0, 2),)
    probabilities[0, 2] = F(1)
    assert row.pairs[0, 2] == F(1, 5)

    grid = Grid(((ZERO, ZERO), (ZERO, ZERO)), ((1, 1),) * 2, ((1, 1),) * 2)
    arcs = [Arc((1, 1), (2, 2), F(3, 5))]
    assert optimize(grid, iter(arcs), lam=1) == optimize(grid, arcs, lam=1)
    assert certificate(grid, iter(arcs), 1) == certificate(grid, arcs, 1)
    assert optimize(grid, arcs, lam=1).score == RealScore.rational(F(3, 5))


if __name__ == "__main__":
    check_matrix_and_arc_inputs()
    check_pairs()
    count = check_merges()
    rescue_example()
    check_same_vectors()
    separator_example()
    print(f"72 exact full-matrix pairs and 100 hybrid grids ({count} literal merge paths) checked.")
    print("The full-matrix arc changes the unique vector-only decision and the fast certificate is exact.")
    print("A separate live-arc example improves an additive bracket [4,7] to the exact optimum 6.")
