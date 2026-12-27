"""Independent rational crossing, literal-NNI and small exact distance checks."""
from fractions import Fraction as Q
from itertools import permutations,combinations
from random import Random
from pathlib import Path
import json
from gap import *
from check_package import check as check_package
from general_support import run as check_general_support


def independent_adjacent(a,b):
    # Rooted NNI changes exactly one internal clade. For valid binary trees,
    # sharing all other clades is equivalent to one contracted-edge refinement.
    A,B=clades(a),clades(b)
    return leaves(a)==leaves(b) and len(A-B)==1 and len(B-A)==1



def histories(blocks, times):
    if len(blocks) == 1:
        yield []
        return
    for x, y in combinations(blocks, 2):
        rest = [z for z in blocks if z != x and z != y]
        for tail in histories(rest + [min(x,y)], times[1:]):
            yield [(x, y, times[0])] + tail


def wall_checks(reference=None):
    from gap import _chain, _tree
    from itertools import product
    visits = dict(admitted=0, jumps=0, rejected=0, simultaneous=0, nonminimal=0)
    distances = {}
    def test(a, b):
        out = nni_itinerary(a, b)
        if not out["simple"]:
            visits['simultaneous'] += 1
        if reference is not None:
            reference(a,b,out)
        if not out['chord']:
            assert out['reason'] == 'nonpartition prefix'
            visits['rejected'] += 1
            return
        if not out['nni']:
            assert any(e['kind']=='jump' for e in out['events'])
            visits['jumps'] += 1
            return
        visits['admitted'] += 1
        u, v = _tree(_chain(a)[0]), _tree(_chain(b)[0])
        original = clades(u)
        shared = original & clades(v)
        current = original
        for event in out['events']:
            if event['kind'] == 'NNI':
                expected = (current - {frozenset(event['removed'][0])}) | {frozenset(event['added'][0])}
                assert shared <= expected
                u, = [w for w in neighbors(u) if clades(w) == expected]
                current = expected
        assert u == v
        if len(a) <= 4:
            s = _tree(_chain(a)[0])
            if (s, v) not in distances:
                distances[s, v] = nni_distance(s, v)
            d = distances[s,v]
            assert triplet_lower_bound(s,v) <= d <= out['topology_changes']
            visits['nonminimal'] += int(d < out['topology_changes'])

    for times in ([1,8,9], [1,2,9], [1,2,3]):
        hs = list(histories(list(range(4)), times))
        for a, b in product(hs, repeat=2):
            test(a,b)
    def quartet(t, x, y):
        return [(0,x,1),(y,3,t),(0,3,9)]
    ok = nni_itinerary(quartet(8,1,2),quartet(8,2,1),True)
    assert ok['nni'] and ok['shortest'] and ok['squared_distance'] == '128'
    assert [e['time'] for e in ok['events']] == ['1/8','1/2','7/8']
    assert not nni_itinerary(quartet(2,1,2),quartet(2,2,1))['nni']
    a = [(0,1,1),(0,2,2),(3,4,3),(0,3,4)]
    b = [(3,4,1),(0,2,2),(0,1,3),(0,3,4)]
    test(a,b)
    mixed = nni_itinerary(a,b,True)
    assert not mixed['simple'] and mixed['nni'] and mixed['shortest']
    assert mixed['topology_changes'] == 1 and mixed['events'][0]['crossings'] == 3
    a = [(0,1,1),(0,2,2),(3,4,3),(5,6,4),(3,5,5),(0,3,6)]
    b = [(0,2,1),(0,1,2),(5,6,3),(3,4,4),(3,5,5),(0,3,6)]
    test(a,b)
    mixed = nni_itinerary(a,b)
    assert mixed['nni'] and mixed['topology_changes'] == 1 and mixed['events'][0]['crossings'] == 2
    for n in range(3, 12):
        a,b = rational_fixture(n)
        def star(z):
            return sorted([(0,i,t) for i,t in enumerate(z,1)],key=lambda e:e[2])
        test(star(a),star(b))
        exact = nni_itinerary(star(a),star(b))
        assert exact['topology_changes'] == (n-1)*(n-2)//2
        assert exact['squared_distance'] == itinerary(a,b)['squared_distance']
    rng = Random(111)
    def sample(n):
        labels = list(range(n))
        events = []
        for t in sorted(rng.sample(range(1, 100000), n-1)):
            i,j = rng.sample(labels,2)
            events.append((i,j,t))
            labels.remove(j)
        return events
    for n in range(5, 10):
        for _ in range(45):
            test(sample(n),sample(n))
    assert all(visits.values())
    return visits



def run():
    counts={'explicit_families':0,'literal_shortcut_edges':0,'simple_geodesic_edges':0,
            'permutation_profiles':0,'rational_events':0,'exact_bfs_pairs':0,
            'genericity_linear_fixtures':0,'degenerate_fixtures':0,'prefix_block_profiles':0}
    rng=Random(20261130)
    small=[]
    for n in range(3,25):
        a,b=rational_fixture(n);r=itinerary(a,b,True);p=shortcut(n)
        m=n-1
        assert r['simple'] and r['inversions']==m*(m-1)//2
        assert len(r['events'])==r['inversions']
        assert p[0]==r['trees'][0] and p[-1]==r['trees'][-1]
        assert len(p)-1==2*n-5
        assert len(clades(p[0])-clades(p[-1]))==n-2
        for x,y in zip(p,p[1:]):
            assert independent_adjacent(x,y)
            # Check literal rooted moves at bounded sizes.
            if n<=10:assert y in neighbors(x)
            counts['literal_shortcut_edges']+=1
        for x,y in zip(r['trees'],r['trees'][1:]):
            assert independent_adjacent(x,y)
            counts['simple_geodesic_edges']+=1
        for e in r['events']:
            i,j=e['crossing_pairs'][0];t=Q(e['s'])
            assert t==Q(1,1+2**i+2**j)
            assert (1-t)*a[i-1]+t*b[i-1]==(1-t)*a[j-1]+t*b[j-1]
            assert 0<t<1
            counts['rational_events']+=1
        if n<=7:
            d=nni_distance(p[0],p[-1]);assert d==2*n-5
            assert triplet_lower_bound(p[0],p[-1])==2*n-5
            assert Q(n-1,4)<=Q(r['inversions'],d)<=Q(n-1,2)
            small.append({'n':n,'geodesic_moves':r['inversions'],'nni_distance':d})
            counts['exact_bfs_pairs']+=1
        counts['explicit_families']+=1
    # Exhaustive endpoint permutations at m<=5. Choose random rational times,
    # compare the merge-sort event list to an independent quadratic inversion list.
    for m in range(2,6):
        for perm in permutations(range(m)):
            a=[Q(i+1) for i in range(m)]
            b=[Q(11*perm[i]+rng.randrange(1,10),11) for i in range(m)]
            out=itinerary(a,b,True)
            inv={(i+1,j+1) for i,j in combinations(range(m),2) if b[i]>b[j]}
            actual={tuple(pair) for ev in out['events'] for pair in ev['crossing_pairs']}
            assert inv==actual and out['inversions']==len(inv)
            for event in out['events']:
                t=Q(event['s'])
                for i,j in event['crossing_pairs']:
                    assert (1-t)*a[i-1]+t*b[i-1]==(1-t)*a[j-1]+t*b[j-1]
            if out['simple']:
                assert all(independent_adjacent(x,y) for x,y in zip(out['trees'],out['trees'][1:]))
            # Independently decompose at every common prefix-set boundary.
            final=sorted(range(1,m+1),key=lambda i:b[i-1])
            cuts=[0]+[k for k in range(1,m) if set(final[:k])==set(range(1,k+1))]+[m]
            sizes=[v-u for u,v in zip(cuts,cuts[1:])]
            r=sum(x-1 for x in sizes)
            assert r==m-len(sizes)
            assert out['inversions']<=sum(x*(x-1)//2 for x in sizes)<=r*(r+1)//2
            assert len(clades(comb(0,range(1,m+1)))-clades(comb(0,final)))==r
            if r==0:assert out['inversions']==0
            else:
                assert Q(out['inversions'],r)<=Q(r+1,2)<=Q(m,2)
            counts['prefix_block_profiles']+=1
            counts['permutation_profiles']+=1
    # Every coincidence linear form is nonzero. Detect a nonzero basis evaluation.
    for m in range(2,10):
        a=list(map(Q,range(1,m+1)));pairs=list(combinations(range(m),2))
        for p,q in combinations(pairs,2):
            i,j=p;k,l=q
            coeff=[(a[l]-a[k])*((v==i)-(v==j))-(a[j]-a[i])*((v==k)-(v==l)) for v in range(m)]
            assert any(coeff)
            counts['genericity_linear_fixtures']+=1
    for a,b in [([1,2,3],[3,2,1]),([1,2,3,4],[4,3,2,1]),([1,2,3],[1,2,3])]:
        out=itinerary(a,b)
        expected=sum((a[i]-a[j])*(b[i]-b[j])<0 for i,j in combinations(range(len(a)),2))
        assert out['inversions']==expected
        assert (expected==0) or not out['simple']
        counts['degenerate_fixtures']+=1
    result={'status':'PASS','checks':counts,'small_exact_distances':small,'package':check_package(),'general_support':check_general_support(),
            'general_flags':wall_checks()}
    (Path(__file__).parent/'results.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))


if __name__=='__main__':run()
