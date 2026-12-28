"""Literal cyclic symbol strings versus the proposed Noisy graph encoding."""
from fractions import Fraction
from itertools import combinations,permutations

def nu(order,pair):
    bits=[int(x in pair) for x in order]
    return sum(bits[i]!=bits[(i+1)%len(bits)] for i in range(len(bits)))

orders_checked=0
for n in range(4,9):
    orders=[(0,)+p for p in permutations(range(1,n))]
    pair=frozenset((0,1))
    distribution=[nu(c,pair) for c in orders]
    q_adj=Fraction(sum(x>2 for x in distribution),len(distribution))
    assert q_adj==Fraction(n-3,n-1)
    for c,observed in zip(orders,distribution):
        adj=any(frozenset((c[i],c[(i+1)%n]))==pair for i in range(n))
        assert observed==(2 if adj else 4)
    assert sum(x>4 for x in distribution)==0
    orders_checked+=len(orders)

n=5
edge_list=list(map(frozenset,combinations(range(n),2)))
orders=[(0,)+p for p in permutations(range(1,n))]
graph_cases=0
for mask in range(1<<len(edge_list)):
    columns=[e for i,e in enumerate(edge_list) if mask>>i&1]
    for c in orders:
        retained=sum(nu(c,e)==2 for e in columns)
        tour_edges=[frozenset((c[i],c[(i+1)%n])) for i in range(n)]
        metric_cost=sum(1 if e in columns else 2 for e in tour_edges)
        assert retained+metric_cost==2*n
        assert retained<=n
        assert (retained==n)==all(e in columns for e in tour_edges)
        graph_cases+=1
print(f'Independent literal audit: {orders_checked} shuffled cycles; {graph_cases} graph-cycle pairs; exact q, TSP identity, Hamiltonicity threshold passed.')
