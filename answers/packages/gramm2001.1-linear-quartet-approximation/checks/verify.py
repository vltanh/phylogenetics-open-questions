from collections import Counter
from itertools import combinations, product
from random import Random
from algorithm import quartet_approx, rooted_approx
from mincut import mincut_tree
from trees import MARK, edges, expand, leaves, loss, outgroup, projected_problem, quartet, trees


def test_paths():
    # Exhaust all placements of three nonbackbone leaves on the three edges of
    # (0,1), every shape at each edge and all three outgroup choices per triple.
    base = (0,1)
    spots = list(edges(base))
    triples = list(combinations(range(5),3))
    choices = 0
    for assignment in product(spots,repeat=3):
        placed = dict(zip(range(2,5),assignment))
        locs = [list(trees({MARK}|{x for x,e in placed.items() if e==loc})) for loc in spots]
        for shapes in product(*locs):
            local = dict(zip(spots,shapes))
            full = expand(base,local)
            for t in triples:
                for w in t:
                    one = {(t,w):1}
                    fixed, weighted = projected_problem(base,placed,one)
                    assert loss(full,one) == fixed+sum(loss(local[e],v) for e,v in weighted.items())
            choices+=1
    return choices


def test_anchor():
    rooted = sorted(trees(range(4)),key=str)
    triples = list(combinations(range(4),3))
    for a,b in product(rooted,repeat=2):
        if quartet(a,range(4)) != quartet(b,range(4)):
            assert any(outgroup(a,t)!=outgroup(b,t) for t in triples)
    return len(rooted)**2


def test_solver():
    rng=Random(831)
    triples=list(combinations(range(5),3))
    candidates=list(trees(range(5)))
    for _ in range(60):
        weight=Counter({(t,w):rng.randrange(8) for t in triples for w in t})
        tree=mincut_tree(range(5),weight)
        assert loss(tree,weight)<=3*min(loss(s,weight) for s in candidates)
    for truth in candidates[:12]:
        data={t:outgroup(truth,t) for t in triples}
        found=rooted_approx(range(5),data,backbone_size=2,repair_limit=1)
        assert all(outgroup(found,t)==w for t,w in data.items())
    for _ in range(12):
        qs={t:rng.choice(list(combinations(t,2))) for t in combinations(range(5),4)}
        found=quartet_approx(range(5),qs,backbone_size=2,repair_limit=1)
        def cost(tree):
            return sum(set(quartet(tree,t)) not in (set(p),set(t)-set(p)) for t,p in qs.items())
        assert cost(found)<=5*min(map(cost,candidates))
    qtruth=((0,1),((2,3),(4,(5,6))))
    qs={t:quartet(qtruth,t) for t in combinations(range(7),4)}
    lifted=quartet_approx(range(7),qs,backbone_size=2,repair_limit=0)
    assert all(quartet(lifted,t)==w for t,w in qs.items())
    return 85



def restrict(tree, labels):
    if isinstance(tree,int):
        return tree if tree in labels else None
    a,b=(restrict(c,labels) for c in tree)
    if a is None:
        return b
    if b is None:
        return a
    return a,b


def test_backbone():
    checked=0
    for truth in trees(range(5)):
        for anchors in combinations(range(5),3):
            base=restrict(truth,anchors)
            placements={}
            for x in set(range(5))-set(anchors):
                ts=[(x,a,b) for a,b in combinations(anchors,2)]
                possible=[e for e in edges(base) if all(
                    outgroup(expand(base,{e:(MARK,x)}),t) == outgroup(truth,t) for t in ts)]
                assert len(possible)==1
                placements[x],=possible
            requests={(t,w):i+1 for t in combinations(range(5),3) for i,w in enumerate(t)}
            fixed,weighted=projected_problem(base,placements,requests)
            ee=list(edges(base))
            for local in product(*(trees({MARK} | {x for x,e in placements.items() if e==loc}) for loc in ee)):
                decoration=dict(zip(ee,local))
                assert loss(expand(base,decoration),requests)==fixed+sum(
                    loss(decoration[e],weighted[e]) for e in ee)
            checked+=1
    return checked


if __name__=='__main__':
    print(test_paths(),'decorated trees;',test_anchor(),'pairs of rooted restrictions;',test_solver(),'solver oracles;',test_backbone(),'three-anchor placements.')
