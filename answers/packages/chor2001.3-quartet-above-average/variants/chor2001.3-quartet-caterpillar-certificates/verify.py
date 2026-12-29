"""Independent checks using path distances, direct orders and exact sparse elimination."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from math import comb
from random import Random

from caterpillar import best_order, constant_scores, middle_weights, project, six_votes


def order_score(order, votes):
    rank = {v:i for i,v in enumerate(order)}
    return sum(w for a,b,c,d,w in votes if max(rank[a],rank[b]) < min(rank[c],rank[d])
               or max(rank[c],rank[d]) < min(rank[a],rank[b]))


def tree_edges(n):
    trees = [[(0,-1), (1,-1), (2,-1)]]
    for v in range(3,n):
        h = 1-v
        trees = [edges[:i] + edges[i+1:] + [(a,h),(b,h),(v,h)]
                 for edges in trees for i,(a,b) in enumerate(edges)]
    return trees


def distances(edges):
    adj = {}
    for a,b in edges:
        adj.setdefault(a,[]).append(b)
        adj.setdefault(b,[]).append(a)
    out = {}
    for v in adj:
        stack = [(v,None,0)]
        while stack:
            u,parent,dist = stack.pop()
            out[v,u] = dist
            stack.extend((w,u,dist+1) for w in adj[u] if w != parent)
    return out


def score_tree(dist, votes):
    return sum(w for a,b,c,d,w in votes if dist[a,b]+dist[c,d] < dist[a,c]+dist[b,d]
               and dist[a,b]+dist[c,d] < dist[a,d]+dist[b,c])


def projection_rank(n):
    """Process columns of L as sparse rational vectors using exact echelon elimination."""
    basis = {}
    for a,b,c,d in combinations(range(n),4):
        matchings = ((a,b,c,d),(a,c,b,d),(a,d,b,c))
        local = []
        for i,j,k,l in matchings:
            local.append({(v,*sorted((x,y))) for v,x,y in ((i,k,l),(j,k,l),(k,i,j),(l,i,j))})
        for first in local[1:]:
            col = {e: Fraction(1) for e in first}
            for e in local[0]:
                col[e] = col.get(e,0) - 1
            col = {e:w for e,w in col.items() if w}
            while col:
                head = min(col)
                scale = col[head]
                if head not in basis:
                    basis[head] = {e: w/scale for e,w in col.items()}
                    break
                for e,t in basis[head].items():
                    value = col.get(e,0) - scale*t
                    if value:
                        col[e] = value
                    else:
                        col.pop(e,None)
    return len(basis)


def main():
    votes = six_votes()
    assert len({tuple(sorted(r[:4])) for r in votes}) == len(votes) == 15
    mass, loads = project(votes)
    assert mass == 15 and len(loads) == 20 and all(w == [1,1,1] for w in loads.values())
    assert {order_score(p,votes) for p in permutations(range(6))} == {5}
    assert Counter(score_tree(distances(tree),votes) for tree in tree_edges(6)) == {3:5,5:90,6:10}
    order, score = best_order(range(6),votes)
    assert order_score(order,votes) == score == 5

    rng = Random(1300)
    orders_tested = 0
    for n, samples in ((4,30),(5,15),(6,6),(7,3),(8,1)):
        for _ in range(samples):
            votes = []
            for a,b,c,d in combinations(range(n),4):
                for q in ((a,b,c,d),(a,c,b,d),(a,d,b,c)):
                    w = rng.randrange(4) if rng.randrange(3) else 0
                    if w:
                        votes.append((*q,w))
            mass, loads = project(votes)
            middle = middle_weights(loads)
            total = sum(map(sum,middle.values()))
            assert total <= 8*mass
            scores = set()
            for order in permutations(range(n)):
                rank = {x:i for i,x in enumerate(order)}
                b = sum(w[t.index(sorted(t,key=rank.get)[1])] for t,w in middle.items())
                s = order_score(order,votes)
                assert 2*(3*s-mass) == 3*b-total
                scores.add(s)
                orders_tested += 1
            assert constant_scores(loads) == (len(scores)==1)
            witness, best = best_order(range(n),votes)
            assert best == max(scores) == order_score(witness,votes)
    for n in range(4,10):
        assert projection_rank(n) == 2*comb(n,3)-comb(n,2)
    print(f"Passed {orders_tested:,} weighted order-score comparisons, all 105 six-taxon trees,")
    print("the complete fifteen-vote counterexample and rational projection ranks for n = 4,...,9.")


if __name__ == "__main__":
    main()
