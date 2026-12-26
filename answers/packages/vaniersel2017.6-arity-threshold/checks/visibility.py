"""Finite search for recoverable sources of valid labelled subnet observations."""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from math import comb, factorial
from level_one import networks, restrict, gall, tip, fork
from restrict import graph, restricted_graph
from verify import family


def key(raw):
    """Canonical adjacency rows, retaining the root and every label."""
    root, children, leaves = raw
    names = {x:v for v,x in leaves.items() if v in children}
    order = [root] + [names[x] for x in sorted(names)]
    indeg = Counter(v for vs in children.values() for v in vs)
    groups = defaultdict(list)
    for v in children.keys()-set(order):
        groups[indeg[v],len(children[v])].append(v)

    def encode(parts):
        vertices = order+[v for part in parts for v in part]
        index = {v:i for i,v in enumerate(vertices)}
        return tuple(tuple(sorted(index[w] for w in children[v])) for v in vertices)

    choices = [permutations(groups[d]) for d in sorted(groups)]
    return tuple(sorted(names)),min(map(encode,product(*choices)))


def sources(taxa, limit, binary=False):
    """Generate all sources up to the internal vertex limit. Isomorphic copies may recur."""
    names = sorted(taxa)
    n = len(names)
    for h in range(1,limit+1):
        if binary and (h<n-1 or (h-n+1)%2):
            continue
        leaves = dict(enumerate(names,h))
        adj = {v:set() for v in range(h+n)}
        required = {0:2}

        def visit(v):
            if v==n+h:
                if all(len(adj[i])>=required[i] for i in range(h)):
                    raw = 0,adj,leaves
                    if restricted_graph(raw,taxa)[0]==0:
                        yield 0,{i:c.copy() for i,c in adj.items()},leaves.copy()
                return
            if v>=h and sum(max(0,required[i]-len(adj[i])) for i in range(h))>n+h-v:
                return
            eligible = [i for i in range(min(v,h)) if not binary or len(adj[i])<required[i]]
            maximum = 1 if v>=h else min(2 if binary else v,len(eligible))
            for count in range(1,maximum+1):
                for parents in combinations(eligible,count):
                    for i in parents:
                        adj[i].add(v)
                    if v<h:
                        required[v] = 2 if count==1 else 1
                    yield from visit(v+1)
                    for i in parents:
                        adj[i].remove(v)
        yield from visit(1)


def fibre(taxa, observations, binary=False):
    """Subsets must cover all pairs. Each input is a reduced network on its subset."""
    subsets = list(observations)
    assert all(frozenset(x for i,x in names.items() if i in g)==s and 2<=len(s)<=len(taxa)
               and s<=taxa for s,(_,g,names) in observations.items())
    cover = min(sum({x,y}<=s for s in subsets) for x,y in combinations(taxa,2))
    if not cover:
        raise ValueError('A pair of taxa has no observation')
    limit = sum(len(g)-len(s) for s,(_,g,_) in observations.items())//cover
    targets = {s:key(raw) for s,raw in observations.items()}
    return {key(g) for g in sources(taxa,limit,binary)
            if all(key(restricted_graph(g,s))==expected for s,expected in targets.items())}


def check_visibility(raw):
    _,adj,leaves = raw
    taxa = frozenset(leaves.values())
    n = len(taxa)
    retained = {}
    for k in range(n,1,-1):
        total = 0
        for subset in combinations(taxa,k):
            s = frozenset(subset)
            restricted = restricted_graph(raw,s)
            retained[s] = restricted[1].keys()-leaves.keys()
            total += len(retained[s])
            for a in s:
                if k>2:
                    assert restricted_graph(restricted,s-{a})[:2]==restricted_graph(raw,s-{a})[:2]
        assert (len(adj)-n)*comb(n-2,k-2)<=total
    for v in adj.keys()-leaves.keys():
        assert any(all(v in retained[t] for t in retained if s<=t)
                   for s in retained if len(s)==2)


def star_count(m):
    z = tip('z')
    side = frozenset('abcd'[:m])
    labels = side|{'z'}
    target = {frozenset((x,y)):fork(tip(x),tip(y)) for x,y in combinations(side,2)}
    target.update({frozenset((x,'z')):gall(z,(tip(x),),()) for x in side})
    found = [t for t in networks(labels) if all(restrict(t,s)==b for s,b in target.items())]
    assert len(found)==2**(m-1)*factorial(m)
    triples = [frozenset(s) for s in combinations(sorted(labels),3)]
    assert len({tuple(restrict(t,s) for s in triples) for t in found})==len(found)


def check_pairs():
    """Check predictions against binary sources of unrestricted level with at most two reticulations."""
    from assembly import assemble, geometry, minimum
    from joint import blocks

    shared = frozenset('cd')
    predictions = {}
    for core in networks(shared):
        geo = geometry(core)
        edges = sum(len(children) for children in geo[0][1].values())
        base = edges+1-len(geo[0][1])
        a,b = ({key(assemble(geo,{x:r})):r for r in geo[2]} for x in 'ab')
        for i,j in product(a,b):
            requests = a[i],b[j]
            cost = base+len({r for r in requests if r[0]!='leaf'})
            assert (i,j) not in predictions
            predictions[i,j] = minimum(geo,requests),cost
            witness = assemble(geo,dict(zip('ab',requests)))
            assert sum(len(c) for c in witness[1].values())+1-len(witness[1])==cost
    attained = set()
    for raw in sources(shared|{'a','b'},7,True):
        pair = tuple(key(restricted_graph(raw,shared|{x})) for x in 'ab')
        if pair in predictions:
            level,cost = predictions[pair]
            actual = blocks(raw)
            count = sum(len(c) for c in raw[1].values())+1-len(raw[1])
            assert actual>=level and count>=cost
            if (level,cost)==(actual,count):
                attained.add(pair)
    assert attained=={p for p,(_,cost) in predictions.items() if cost<=2}


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run Python with assertions enabled')
    taxa = frozenset('acd')
    def deck(raw):
        return {taxa-{x}:restricted_graph(raw,taxa-{x}) for x in taxa}
    examples = [graph(family(t,'a')) for t in ('cd','dc','split')]
    pairs = deck(examples[0])
    expected = {key(raw) for raw in examples}
    assert len(expected)==3
    assert all({s:key(t) for s,t in deck(raw).items()}=={s:key(t) for s,t in pairs.items()}
               for raw in examples)
    found = fibre(taxa,pairs,True)
    assert found==expected|{key(graph(gall(tip('a'),(fork(tip('c'),tip('d')),),())))}
    for raw in examples:
        assert fibre(taxa,{taxa:raw},True)=={key(raw)}
    star = 0,{0:{1,2,3},1:set(),2:set(),3:set()},{1:'a',2:'c',3:'d'}
    tree_pairs = deck(star)
    assert key(star) in fibre(taxa,tree_pairs)
    assert key(star) not in fibre(taxa,tree_pairs,True)
    assert len(fibre(taxa,tree_pairs,True))==3
    for raw in sources(taxa,4):
        check_visibility(raw)
    for raw in sources(frozenset('abcd'),5,True):
        check_visibility(raw)
    for m in (2,3,4):
        star_count(m)
    star4 = 0,{0:{1,2,3,4},1:set(),2:set(),3:set(),4:set()},{1:'a',2:'b',3:'c',4:'d'}
    obs = {frozenset('abcd')-{i}:restricted_graph(star4,set('abcd')-{i}) for i in 'abc'}
    assert key(star4) in fibre(frozenset('abcd'),obs)
    check_pairs()
    print('Checked pair visibility, nested restrictions, source bounds and ambiguity.')
