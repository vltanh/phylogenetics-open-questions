"""Independent enumeration for projected gap bounds and refinement."""

from fractions import Fraction
from itertools import product
from random import Random

from radicals import RealScore, ZERO
from refine import (Problem, Row, Scoring, prepare_alignment, projected_score,
                    refine)


def paths(i,j):
    if i==j==0:
        yield ()
    if i and j:
        for p in paths(i-1,j-1):
            yield (0,*p)
    if i:
        for p in paths(i-1,j):
            yield (1,*p)
    if j:
        for p in paths(i,j-1):
            yield (2,*p)


def literal_bounds(problem,path,depth):
    lo=hi=ZERO
    i=j=0
    history=()
    for move in path:
        low,high=problem.interval(i,j,move,history)
        lo=lo+low
        hi=hi+high
        history=(*history,move)[-depth:] if depth else ()
        i+=move!=2
        j+=move!=1
    return lo,hi


def random_alignment(rng,lengths):
    rows=[[] for _ in lengths]
    seen=[0]*len(lengths)
    while any(p!=q for p,q in zip(seen,lengths)):
        eligible=[r for r,q in enumerate(lengths) if q>seen[r]]
        chosen=set(rng.sample(eligible,rng.randrange(1,len(eligible)+1)))
        for r,row in enumerate(rows):
            row.append((r,seen[r]) if r in chosen else None)
            seen[r]+=r in chosen
    return tuple(tuple(item for item in col if item is not None) for col in zip(*rows))


def check_bounds():
    rng=Random(210)
    count=0
    for _ in range(125):
        seqs=["".join(rng.choices("ACGU",k=rng.randrange(0,3))) for _ in range(3)]
        rows=[Row.from_pairs(s,[(0,1,"1/4")] if len(s)==2 and rng.randrange(2) else ())
              for s in seqs]
        alignment=random_alignment(rng,tuple(map(len,seqs)))
        scoring=Scoring(alpha=Fraction(rng.randrange(1,5)),open=Fraction(rng.randrange(1,7)),
                        extend=Fraction(rng.randrange(1,4),2),free_ends=bool(rng.randrange(2)),
                        use_unpaired=bool(rng.randrange(2)))
        problem=Problem(rows,alignment,scoring,{rng.randrange(3)})
        exact_depth=problem.exact_depth()
        exact_values=[]
        upper0=[]
        lower0=[]
        for path in paths(problem.a,problem.b):
            recovered=problem.recover(path)
            literal=projected_score(rows,recovered,scoring,problem.pairs)
            exact_values.append(literal)
            low,high=literal_bounds(problem,path,0)
            upper0.append(high)
            lower0.append(low)
            for k in range(1,exact_depth+1):
                newlow,newhigh=literal_bounds(problem,path,k)
                assert not newlow<low and not high<newhigh
                low,high=newlow,newhigh
            assert low==literal==high
            count+=1
        opt,path=problem.optimize(exact_depth)
        assert opt==max(exact_values)
        assert projected_score(rows,problem.recover(path),scoring,problem.pairs)==opt
        assert problem.optimize(0)[0]==max(upper0)
        assert problem.optimize(0,upper=False)[0]==max(lower0)
    return count


def whole_profile_score(problem,path):
    """Direct occupancy-scaled whole-profile gap score for the source comparison."""
    i=j=last=0
    value=ZERO
    for move in path:
        x,y=problem.cell(i,j,move)
        if move==0:
            for (a,p),(b,q) in product(x.items(),y.items()):
                value=value+problem.scoring.residues(problem.rows[a],p,problem.rows[b],q)
        elif not(problem.scoring.free_ends and (j in (0,problem.b) if move==1 else i in (0,problem.a))):
            count=len(problem.left if move==1 else problem.right)
            occupied=len(x if move==1 else y)
            charge=count*problem.scoring.extend+(occupied*problem.scoring.open if move!=last else 0)
            value=value-RealScore.rational(charge)
        i+=move!=2
        j+=move!=1
        last=move
    return value


def check_descent_and_refine():
    rows=[Row.from_pairs(x) for x in ("A","A","CC")]
    scoring=Scoring()
    before=prepare_alignment(rows,("A---","--A-","-C-C"))
    problem=Problem(rows,before,scoring,{0})
    worse=problem.recover((2,0,2))
    candidates=[p for p in paths(problem.a,problem.b) if whole_profile_score(problem,p)==RealScore.rational(4)]
    assert candidates==[(2,0,2)]
    assert whole_profile_score(problem,(1,2,2,2))==ZERO
    assert projected_score(rows,before,scoring)==RealScore.rational(Fraction(-17,2))
    assert projected_score(rows,worse,scoring)==RealScore.rational(-13)
    polished,changes,cert=refine(rows,worse,scoring,splits=({0},{1},{2}),depths=(0,1,2,6))
    assert projected_score(rows,worse,scoring)<projected_score(rows,polished,scoring)
    assert sum((gain for _,gain in changes),ZERO)==projected_score(rows,polished,scoring)-projected_score(rows,worse,scoring)
    assert changes and len(cert)==3 and all(item.upper_gain==ZERO for item in cert)
    return len(changes)


def check_sharp_depth():
    for k in range(1,81):
        rows=[Row.from_pairs(x) for x in ("AA","CC","G"*k)]
        # Row 2 keeps every apparently blank left column in the profile.
        alignment=(((0,0),),)+tuple(((2,i),) for i in range(k))+(((0,1),),((1,0),),((1,1),))
        problem=Problem(rows,alignment,Scoring(),{0,2})
        i,j=k+1,1
        common=(1,)*k
        low,high=problem.interval(i,j,1,common)
        assert high-low==RealScore.rational(8)
        assert problem.exact_depth()==k+1
        a,b=problem.interval(i,j,1,(2,1)+common)
        c,d=problem.interval(i,j,1,(1,2)+common)
        assert a==b and c==d and b-d==RealScore.rational(8)


def check_capped_and_radical_cases():
    aligned = ("A---", "-AAA", "ACA-", "C--A")
    rows = [Row.from_pairs(row.replace("-", "")) for row in aligned]
    start = prepare_alignment(rows, aligned)
    scoring = Scoring(open=Fraction(3), extend=Fraction(1))
    split = {0, 1}
    capped, updates, reports = refine(rows, start, scoring, splits=(split,), depths=(0,))
    assert capped == start and not updates
    report, = reports
    assert report.upper_gain == RealScore.rational(3) and report.exact_depth == 3
    problem = Problem(rows, capped, scoring, split)
    exact_cross = max(projected_score(rows, problem.recover(path), scoring, problem.pairs)
                      for path in paths(problem.a, problem.b))
    current_cross = projected_score(rows, capped, scoring, problem.pairs)
    assert exact_cross - current_cross == RealScore.rational(1)
    exact, updates, reports = refine(rows, capped, scoring, splits=(split,), depths=(0, 3))
    assert projected_score(rows, exact, scoring) == RealScore.rational(3)
    assert len(updates) == 1 and reports[0].upper_gain == ZERO
    complement = Problem(rows, exact, scoring, {2, 3})
    assert complement.optimize(complement.exact_depth())[0] == exact_cross

    rows = [Row.from_pairs("AA", [(0, 1, probability)]) for probability in ("1/2", "1/3")]
    start = prepare_alignment(rows, ("-AA", "AA-"))
    scoring = Scoring(use_unpaired=True)
    exact, updates, reports = refine(rows, start, scoring, depths=(0, 4))
    expected = RealScore(((3, Fraction(8, 3)), (6, Fraction(7, 3))))
    assert updates and projected_score(rows, exact, scoring) == expected
    assert all(report.upper_gain == ZERO for report in reports)


def check_two_sided_depth():
    left_tail, right_tail = 2, 3
    rows = [Row.from_pairs(s) for s in ("AA", "CC", "G" * left_tail, "U" * right_tail)]
    alignment = (
        (((0, 0),),)
        + tuple(((2, i),) for i in range(left_tail))
        + (((0, 1),), ((1, 0),))
        + tuple(((3, j),) for j in range(right_tail))
        + (((1, 1),),)
    )
    problem = Problem(rows, alignment, Scoring(), {0, 2})
    cell = (left_tail + 1, right_tail + 1, 1)
    common = (1,) * left_tail + (2,) * right_tail
    bounds = problem.interval(*cell, common)
    assert bounds[1] - bounds[0] == RealScore.rational(8)
    known_open = problem.interval(*cell, (2, 1) + common)
    known_extend = problem.interval(*cell, (1, 2) + common)
    assert all(low == high for low, high in (known_open, known_extend))
    assert known_open[0] - known_extend[0] == RealScore.rational(8)
    assert problem.exact_depth() == len(common) + 1


if __name__=="__main__":
    count=check_bounds()
    sweeps=check_descent_and_refine()
    check_sharp_depth()
    check_capped_and_radical_cases()
    check_two_sided_depth()
    print(f"125 synthetic profile pairs and {count} literal merge paths agree with the certified bounds.")
    print(f"Source surrogate descent reproduced; monotone refinement accepts {sweeps} strict move(s) and certifies each split.")
    print("80 sharp depth witnesses preserve suffixes but require different exact gap-open charges.")
    print("Capped certificates, irrational scores and two-sided suffix witnesses pass.")
