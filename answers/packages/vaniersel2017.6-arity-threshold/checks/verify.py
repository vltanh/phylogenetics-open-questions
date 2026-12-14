"""Classify every overlapping trinet pair and check the level-two certificates."""
from itertools import product
from collections import Counter
from level_one import networks, restrict, tip, gall
from restrict import graph, restricted_graph, canonical

X = frozenset('abcd')
A, B = frozenset('acd'), frozenset('bcd')
overlap = A & B


def example(which):
    # Both use root 8, reticulation 9 above a, and reticulation 2 above b.
    adj = {0:set(),1:set(),2:{1},3:set(),5:set(),8:{9,7},9:{0}}
    if which == 'opposite':
        adj.update({4:{2,3},6:{10,4},7:{2,6},10:{9,5}})
    else:
        adj.update({4:{10,3},6:{2,5},7:{4,6},10:{9,2}})
    return 8, adj, {0:'a',1:'b',3:'d' if which == 'opposite' else 'c',
                     5:'c' if which == 'opposite' else 'd'}


def family(text, z):
    c, d = tip('c'), tip('d')
    sides = {'cd': ((),(c,d)), 'dc': ((),(d,c)), 'split': ((c,),(d,))}
    return gall(tip(z), *sides[text])


def coded(raw, keep):
    return canonical(restricted_graph(raw, keep))


def main():
    candidates = list(product(networks(A), networks(B)))
    matched = {(a,b) for a,b in candidates if restrict(a,overlap)==restrict(b,overlap)}
    profiles = {(restrict(t,A),restrict(t,B)) for t in networks(X)}
    def is_tree(t):
        return t[0]==0 or t[0]==1 and is_tree(t[1]) and is_tree(t[2])
    trees = {(restrict(t,A),restrict(t,B)) for t in networks(X) if is_tree(t)}
    types = ('cd','dc','split')
    missing = {(family(i,'a'),family(j,'b')) for i,j in product(types,repeat=2) if i!=j}
    assert matched - profiles == missing
    assert len(matched)==432 and len(profiles)==426 and len(trees)==9
    certified = set()
    for kind in ('opposite','parallel'):
        root, adj, leaf = example(kind)
        indeg=Counter(v for children in adj.values() for v in children)
        assert root==8 and indeg[root]==0 and len(adj[root])==2
        assert sum(indeg[v]==2 for v in adj)==2
        for v in adj.keys()-{root}:
            assert (indeg[v],len(adj[v])) in ((1,0),(1,2),(2,1))
        for swap_ab,swap_cd in product((False,True),repeat=2):
            trans=str.maketrans('abcd',('ba' if swap_ab else 'ab')+('dc' if swap_cd else 'cd'))
            labels={v:x.translate(trans) for v,x in leaf.items()}
            raw=(root,adj,labels)
            r, sub, _ = restricted_graph(raw,X)
            assert r==root and sub==adj
            ac,bc=coded(raw,A), coded(raw,B)
            matches={(a,b) for a,b in missing if canonical(graph(a))==ac and canonical(graph(b))==bc}
            assert len(matches)==1
            certified.update(matches)
    assert certified==missing
    assert len(networks(A))==len(networks(B))==36 and len(networks(X))==723
    print('36 labelled trinets per triple, 723 level-one networks on four leaves')
    print('432 pairs agree on the shared binet: 9 have minimum level 0, 417 level 1, and 6 level 2')
    print('Two explicit recoverable two-reticulation graphs and taxon permutations cover all six exceptions.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run Python with assertions enabled')
    main()
