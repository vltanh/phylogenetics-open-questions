#!/usr/bin/env python3
"""Independent exact verification of the six-taxon SBiX certificate (stdlib only)."""
from fractions import Fraction as Q
from itertools import permutations, product

D = [[0, 5, 8, 8, 9, 6], [5, 0, 9, 9, 6, 5], [8, 9, 0, 8, 5, 5],
     [8, 9, 8, 0, 9, 7], [9, 6, 5, 9, 0, 5], [6, 5, 5, 7, 5, 0]]
L0, L1 = (0, (1, 2)), (1, (0, 2))
R0, R1 = (3, (4, 5)), (4, (3, 5))
STATES = [(L0, R0), (L1, R0), (L1, R1), (L0, R1)]


def weighted_leaves(t, weight=Q(1)):
    if isinstance(t, int):
        return [(t, weight)]
    a, b = t
    return weighted_leaves(a, weight / 2) + weighted_leaves(b, weight / 2)


def frustration(a, b, c, d, k=5):
    s = D[a][b] + D[c][d]
    t = min(D[a][c] + D[b][d], D[a][d] + D[b][c])
    return max(Q(0), Q(s-t, (s+t)**k))


def cost(A, B, C, E):
    return sum(wa*wb*wc*wd * frustration(a,b,c,d)
               for (a,wa),(b,wb),(c,wc),(d,wd) in
               product(*(weighted_leaves(t) for t in (A,B,C,E))))


def graph(left, right):
    """Construct the actual unrooted tree by joining subtree roots."""
    adj = {}
    nxt = 6
    def edge(a,b):
        adj.setdefault(a,set()).add(b)
        adj.setdefault(b,set()).add(a)
    def visit(t):
        nonlocal nxt
        if isinstance(t,int):
            return t
        root = nxt
        nxt += 1
        edge(root,visit(t[0])); edge(root,visit(t[1]))
        return root
    edge(visit(left),visit(right))
    return adj


def splits(adj):
    result = set()
    for a in adj:
        for b in adj[a]:
            if a >= b:
                continue
            seen={a}; todo=[a]
            for u in todo:
                for v in adj[u]:
                    if {u,v}=={a,b} or v in seen:
                        continue
                    seen.add(v);todo.append(v)
            side=frozenset(x for x in seen if x<6)
            other=frozenset(range(6))-side
            if min(len(side),len(other))>1:
                result.add(min((side,other),key=lambda x:(len(x),sorted(x))))
    return result


def main():
    assert all(D[i][i]==0 for i in range(6))
    assert all(D[i][j]==D[j][i]>0 for i,j in permutations(range(6),2))
    assert all(D[i][k]<D[i][j]+D[j][k] for i,j,k in permutations(range(6),3))
    sequences = ['00000000000000000000000000', '00100010000011101111100000', '00011101111000010111101111', '11111100000111110000011111', '00000011111111001111111111', '00000000000000111111111111']
    assert all(len(s) == 26 for s in sequences)
    assert all(sum(a != b for a, b in zip(sequences[i], sequences[j])) == 2 * D[i][j]
               for i in range(6) for j in range(6))
    print("Verified binary alignment: six sequences, 26 sites, Hamming matrix exactly 2D.")
    sp=[]
    for left,right in STATES:
        assert sorted(a for a,w in weighted_leaves(left)+weighted_leaves(right))==list(range(6))
        assert sum(w for a,w in weighted_leaves(left))==1
        assert sum(w for a,w in weighted_leaves(right))==1
        adj=graph(left,right)
        assert len(adj)==10 and sum(map(len,adj.values()))==18
        assert all(len(adj[a])==(1 if a<6 else 3) for a in adj)
        sp.append(splits(adj))
    for i in range(4):
        assert len(sp[i]^sp[(i+1)%4])==2  # one internal split replaced: NNI
    deltas=[cost(R0,1,0,2)-cost(R0,0,1,2),
            cost(L1,4,3,5)-cost(L1,3,4,5),
            cost(R1,0,1,2)-cost(R1,1,0,2),
            cost(L0,3,4,5)-cost(L0,4,3,5)]
    for i,delta in enumerate(deltas):
        assert delta < -Q(1,10**9)
        print(f'T{i} -> T{(i+1)%4}: delta = {delta} ({float(delta):.12g})')
    print('Verified: strict metric, four labelled binary trees, four actual NNI moves, four strict improvements.')

if __name__=='__main__':
    main()
