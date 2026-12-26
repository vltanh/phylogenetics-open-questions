#!/usr/bin/env python3
"""Exact rational checks of fixed and variable-date projections."""
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random
from pathlib import Path
import json
import sys
sys.dont_write_bytecode = True
from trees import Node, leaves, normalize, pair_tables, caterpillar_support
from projection import project, sampled_ancestor_labels
from spectral_check import topologies, dated, feature, frob_sq_difference


def matrix(tree):
    vs = sorted(leaves(tree)); h, _ = pair_tables(tree)
    return {(u, v): (Q(0) if u == v else h[tuple(sorted((u, v)))]) for u in vs for v in vs}


def internal_times(tree):
    if isinstance(tree, int):
        return []
    return [tree.time]*(len(tree.children)-1) + [x for c in tree.children for x in internal_times(c)]


def assign(shape, times):
    it = iter(times)
    def rec(t):
        if isinstance(t, int):
            return t
        cs = tuple(rec(c) for c in t)
        return Node(next(it), cs)
    return rec(shape)


def joint_checks():
    """Compare with every label subset and a separate exact distance calculation."""
    from projection import joint_project, integer_tree, cutoff
    from itertools import chain
    def clade_terms(v,parent):
        birth = Q(0) if isinstance(v,int) else v.time
        yield leaves(v),birth,parent
        if not isinstance(v,int):
            for child in v.children:
                yield from clade_terms(child,birth)
    rng = Random(508)
    trials = 0
    for n in range(2,7):
        labels = range(n)
        subsets = [frozenset(x) for j in range(n+1) for x in combinations(labels,j)]
        for trial in range(12):
            tree = (Node(Q(0),tuple(labels)) if trial == 0 else
                    dated(rng.choice(topologies(labels)),scale=1))
            dates = {i: Q(rng.randint(0,4*n),rng.randint(1,5)) for i in labels}
            if trial == 0:
                dates = {i:Q(0) for i in labels}
            result = joint_project(tree,dates)
            p = result["dates"]
            assert all(0 <= p[i] <= dates[i] for i in labels)
            assert joint_project(result["tree"],p)["squared_distance"] == 0
            scale,cap,nodes,scaled = integer_tree(tree,dates)
            terms = list(clade_terms(tree,Q(cap,scale)))
            # At all breakpoints and their midpoints every competing cost is affine between tests.
            levels = sorted(set(p.values()) | {x for S,a,b in terms for x in (a,b)})
            for t in chain(levels, ((a+b)/2 for a,b in zip(levels,levels[1:]))):
                scores = {}
                for A in subsets:
                    scores[A] = sum(2*t-dates[i] for i in A) - sum(
                        max(t-a,0)-max(t-b,0) for S,a,b in terms if S<=A)
                best = min(scores.values())
                late = frozenset(i for i in labels if p[i] >= t)
                assert scores[late] == best
                for i in labels:
                    cost,chosen = cutoff(nodes,scaled,t*scale,i)
                    assert cost == best*scale and chosen == (i in late)
            loss = sum((p[i]-dates[i])**2+p[i]**2 for i in labels)
            for S,a,b in terms:
                m = min(p[i] for i in S)
                loss -= max(m-a,0)**2 - max(m-b,0)**2
            assert loss == result["squared_distance"]
            trials += 1
    demo=Node(Q(5),(Node(Q(2),(0,1)),2))
    dates={0:Q(0),1:Q(7),2:Q(1)}
    result=joint_project(demo,dates)
    assert result["dates"] == {0:0,1:Q(9,2),2:1}
    assert result["squared_distance"] == Q(25,2)
    # Shared thresholds when the first label alone cannot stay late.
    both=joint_project(Node(Q(0),(0,1)),{0:6,1:7})
    assert set(both["dates"].values()) == {Q(13,3)}
    flip=joint_project(demo,{0:0,1:11,2:1})
    assert flip["dates"][1] == Q(13,2) and matrix(flip["tree"])[0,2] == 5
    return trials


def main():
    rng = Random(17012026)
    counts = {"matrix_projection_cases": 0, "threshold_identities": 0,
              "semigroup_cases": 0, "spectral_pythagorean_cases": 0,
              "joint_event_selection_cases": 0, "leaf_ray_cases": 0,
              "boundary_and_demo_cases": 0}
    for n in range(2, 6):
        for shape in topologies(range(n)):
            t = dated(shape); h = matrix(t)
            for vals in product([Q(0), Q(1), Q(n)], repeat=n):
                l = dict(enumerate(vals))
                out = project(t, l); r = matrix(out["tree"])
                expected = {(u,v): (Q(0) if u == v else max(h[u,v],l[u],l[v]))
                            for u in range(n) for v in range(n)}
                assert r == expected
                for u, v, w in product(range(n), repeat=3):
                    assert r[u,v] <= max(r[u,w],r[w,v])
                assert matrix(project(out["tree"],l)["tree"]) == r
                for s in sorted(set(h.values()) | set(vals)):
                    for u,v in combinations(range(n),2):
                        assert (r[u,v] <= s) == (h[u,v] <= s and l[u] <= s and l[v] <= s)
                    counts["threshold_identities"] += 1
                m = {u: Q((2*u+1) % (n+2)) for u in range(n)}
                both = {u:max(l[u],m[u]) for u in range(n)}
                assert matrix(project(out["tree"],m)["tree"]) == matrix(project(t,both)["tree"])
                counts["semigroup_cases"] += 1
                counts["matrix_projection_cases"] += 1
            for u in range(n):
                order = [v for v in range(n) if v != u] + [u]
                g = caterpillar_support(t,order)
                incident = [i for i,e in enumerate(g) if u in e]
                assert len(incident) == 1
                a = [h[x,y] for x,y in g]
                f = min(h[u,v] for v in range(n) if v != u)
                assert a[incident[0]] == f
                origin = sum((x*x for x in internal_times(t)),Q(0))
                assert sum((x*x for x in a),Q(0)) == origin
                for c in [Q(0),Q(1,2),Q(1),Q(n),Q(2*n)]:
                    z = [Q(0)]*len(g); z[incident[0]] = c
                    actual = sum(((x-y)**2 for x,y in zip(a,z)),Q(0))
                    assert actual == origin+c*c-2*c*f
                    counts["leaf_ray_cases"] += 1
    for n in range(2,8):
        shapes = topologies(range(n)) if n <= 5 else None
        def random_shape(vs):
            if len(vs)==1:return vs[0]
            vs=list(vs); rng.shuffle(vs); cut=rng.randrange(1,len(vs))
            return (random_shape(vs[:cut]),random_shape(vs[cut:]))
        for _ in range(40):
            shape = rng.choice(shapes) if shapes else random_shape(range(n))
            t = dated(shape,scale=2)
            l = {v:Q(rng.randrange(3*n),rng.randrange(1,4)) for v in range(n)}
            out=project(t,l); g=out["edges"]; a=out["input_times"]; r=out["projected_times"]
            shape2 = rng.choice(shapes) if shapes else random_shape(range(n))
            u = project(dated(shape2,scale=3),l)["tree"]
            ft,fr,fu = feature(t,g),feature(out["tree"],g),feature(u,g)
            diag=lambda v:[[v[i] if i==j else Q(0) for j in range(n-1)] for i in range(n-1)]
            assert ft==diag(a) and fr==diag(r)
            assert all(fu[i][i]>=out["date_thresholds"][i] for i in range(n-1))
            assert frob_sq_difference(fu,ft)>=out["squared_distance"]+frob_sq_difference(fu,fr)
            counts["spectral_pythagorean_cases"]+=1
        for _ in range(100):
            shape = rng.choice(shapes) if shapes else random_shape(range(n))
            positions=list(range(1,2*n)); rng.shuffle(positions)
            internal=sorted(positions[:n-1]); dates=positions[n-1:]
            t=assign(shape,list(map(Q,internal))); l=dict(enumerate(map(Q,dates)))
            out=project(t,l)
            sources=list(map(Q,internal+dates))
            selected=sorted(internal_times(out["tree"]))
            assert len(selected)==n-1 and len(set(selected))==n-1
            indices=[sources.index(x) for x in selected]
            shift=[Q(rng.randrange(-3,4),100) for _ in sources]
            perturbed=[x+y for x,y in zip(sources,shift)]
            t2=assign(shape,perturbed[:n-1]); l2=dict(enumerate(perturbed[n-1:]))
            selected2=sorted(internal_times(project(t2,l2)["tree"]))
            assert selected2==[perturbed[i] for i in indices]
            output_sq=sum(((x-y)**2 for x,y in zip(selected,selected2)),Q(0))
            input_sq=sum((x*x for x in shift),Q(0))
            assert output_sq<=input_sq
            counts["joint_event_selection_cases"]+=1
    demo=Node(Q(5),(Node(Q(2),(0,1)),2)); dates={0:Q(0),1:Q(7),2:Q(1)}
    result=project(demo,dates)
    assert result["squared_distance"]==25
    assert matrix(result["tree"])[0,2]==5
    assert sampled_ancestor_labels(result["tree"],dates)==[1]
    counts["boundary_and_demo_cases"]+=1
    for n in range(2,9):
        star=Node(Q(0),tuple(range(n))); dates={v:Q(v//2) for v in range(n)}
        out=project(star,dates)
        h=matrix(out["tree"])
        assert all(h[u,v]==max(dates[u],dates[v]) for u,v in combinations(range(n),2))
        counts["boundary_and_demo_cases"]+=1
    counts["joint_projection_cases"]=joint_checks()
    print(json.dumps(counts,indent=2,sort_keys=True))
    return counts


if __name__=="__main__":
    main()
