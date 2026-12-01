#!/usr/bin/env python3
"""Independent finite checks for the marker construction and tail calculator."""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict, deque
from pathlib import Path
import random
import json
from tail_bound import block, coefficients, bound
from coalescent import trees, clades, labels, node, seq, pmf


def split_family(t):
    all_labels = labels(t)
    anchor = min(all_labels)
    out = set()
    for a in clades(t):
        if anchor in a:
            a = all_labels-a
        if 2 <= len(a) <= len(all_labels)-2:
            out.add(frozenset(a))
    return frozenset(out)


def compatible(a, b):
    return a <= b or b <= a or not a & b


def graph(n):
    states = set(map(split_family, trees(tuple(range(n)))))
    buckets = defaultdict(list)
    for s in states:
        for a in s:
            buckets[s-{a}].append(s)
    edges = {s:set() for s in states}
    for states_here in buckets.values():
        assert len(states_here) == 3
        for s in states_here:
            edges[s].update(t for t in states_here if t != s)
    return edges


def distances(edges, source):
    d = {source:0}
    q = deque([source])
    while q:
        s=q.popleft()
        for t in edges[s]:
            if t not in d:
                d[t]=d[s]+1;q.append(t)
    assert len(d)==len(edges)
    return d


def main():
    counts = defaultdict(int)
    # Independent specified-sequence Kingman kernel, not the block formula.
    for x, u in product([F(0), F(1,10), F(1,2), F(9,10), F(1)], repeat=2):
        y = u**3
        first = seq(4,1,u)+3*seq(4,2,u)+3*seq(4,3,u)
        second = seq(4,2,u)+seq(4,3,u)
        qs=block(x,y)
        assert qs[2] == 4*x*x*first
        assert qs[1] == 4*x*x*second
        assert sum(qs)==1 and all(q>=0 for q in qs)
        counts['independent_branch_kernel_cases'] += 1

    # Every local witness is incompatible with exactly the asserted markers.
    markers=[frozenset([1,2]),frozenset([3,4])]
    patterns=[({1,3},(0,1)),({1,4},(0,1)),({2,3},(0,1)),({2,4},(0,1)),
              ({1,2,3},(1,)),({1,2,4},(1,)),({1,3,4},(0,)),({2,3,4},(0,))]
    for g in trees(tuple(range(5))):
        sf=split_family(g)
        assert all(compatible(a,b) for a,b in product(sf,repeat=2))
        for w,lost in patterns:
            if frozenset(w) in sf:
                assert all(markers[i] not in sf for i in lost)
                counts['literal_tree_witness_checks'] += 1

    # Exhaustive actual unrooted NNI graphs; a move changes exactly one split.
    for n in range(4,8):
        edges=graph(n)
        source=min(edges,key=lambda s:sorted(map(sorted,s)))
        ds=distances(edges,source)
        for s,ns in edges.items():
            assert len(ns)==2*(n-3)
            assert len(source-s)<=ds[s]
            for t in ns:
                assert len(s-t)==len(t-s)==1
                counts['directed_nni_edges'] += 1
        counts['unrooted_tree_states'] += len(edges)

    # Full five-taxon MSC law versus marker stochastic lower bound.
    species=node(node(node(1,2),node(3,4)),0)
    x=F(999,1000);u=F(1,10);y=u**3
    rooted=pmf(species,{frozenset([1,2]):x,frozenset([3,4]):x,
                        frozenset([1,2,3,4]):u})
    unrooted=defaultdict(F)
    for g,p in rooted.items():unrooted[split_family(g)]+=p
    assert sum(unrooted.values())==1
    ds=distances(graph(5),split_family(species))
    qs=block(x,y)
    for k in range(5):
        true_cdf=sum(p for s,p in unrooted.items() if ds[s]<=k)
        marker_cdf=sum(qs[:k+1])
        assert true_cdf<=marker_cdf
        counts['full_msc_cdf_comparisons'] += 1

    # Independent check of the local mode used in the outside-anomaly extension.
    balanced=node(node(0,1),node(2,3))
    for xx in [F(0), F(1,2), F(6,7), F(999,1000), F(1)]:
        law=pmf(balanced,{frozenset([0,1]):xx,frozenset([2,3]):xx})
        p=(1-2*xx/3)**2
        q=xx**2/9
        c1=xx/3-5*xx**2/18
        c2=xx**2/18
        assert law[balanced]==p
        assert sorted(law.get(g,F(0)) for g in trees(tuple(range(4)))) == sorted([p]+[q]*2+[c1]*4+[c2]*8)
        if xx>=F(6,7):
            assert max(law.get(g,F(0)) for g in trees(tuple(range(4))) if g!=balanced)==q
            assert p-q==(1-xx)*(1-xx/3)
        counts['balanced_block_mode_checks'] += 1

    # Reference sum over all 3^m outcomes, independent of the truncated DP.
    rng=random.Random(2013)
    for m in range(7):
        for case in range(15):
            bs=[block(F(rng.randrange(11),10),F(rng.randrange(11),10)) for _ in range(m)]
            direct=defaultdict(F)
            for outcome in product(range(3),repeat=m):
                w=F(1)
                for b,j in zip(bs,outcome):w*=b[j]
                direct[sum(outcome)]+=w
            assert sum(direct.values())==1
            for k in range(2*m+2):
                cs=coefficients(bs,k)
                assert all(v==direct[j] for j,v in enumerate(cs))
                cdf=sum(cs)
                for z in [F(1,3),F(1,2),F(3,4)]:
                    pgf=F(1)
                    for b in bs:pgf*=b[0]+b[1]*z+b[2]*z*z
                    assert z**k*cdf<=pgf
                    counts['exact_cdf_pgf_comparisons'] += 1
    f=qs[0]+qs[1]/2+qs[2]/4
    beta=16*f**3
    assert f==F(780665332223,2000000000000)
    assert beta==F(475767400508642888542421866752173567,500000000000000000000000000000000000)
    assert 0<beta<1
    for r in range(11):
        assert sum(coefficients([qs]*(3*r),4*r)) <= beta**r
        counts['linear_radius_certificates'] += 1
    example=bound([qs]*300,300,10000)
    counts['all_checks_passed']=True
    result={'counts':dict(counts),'explicit_block':list(map(str,qs)),
            'half_pgf':str(f),'beta':str(beta),'beta_float':float(beta),
            'example_1201_taxa_10000_loci':example,
            'lean_compiled':False}
    (Path(__file__).parent/'results.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'counts':dict(counts),'beta':str(beta),
                      'example_any_near_upper_bound':example['any_locus_near_upper_bound_float'],
                      'lean_compiled':False},indent=2))


if __name__=='__main__':main()
