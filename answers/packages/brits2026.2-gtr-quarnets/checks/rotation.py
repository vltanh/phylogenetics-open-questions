"""A commuting quartet with a common pair eigenspace that contains distinct edge modes."""

from itertools import combinations, permutations

from verify import Q, distribution, transition
from gtr_quarnets import (basis_norms, canonical, decode, edge_witness, moment, transform,
                          triples, triple_flags)


def check():
    pi = (Q(1, 4),) * 4
    phi = ((1, 1, 1, 1), (1, 1, -1, -1), (1, -1, 1, -1), (1, -1, -1, 1))
    roots = (Q(1, 2), Q(2, 3), Q(3, 5))
    f = tuple(u*u for u in roots)
    r = (Q(1, 3), Q(1, 4), Q(1, 5))
    k = Q(1, 10)
    m = tuple(x*(1+y)/2 for x,y in zip(r, f))
    pendant = tuple(k/u for u in roots)
    span = tuple(k*u/x for u,x in zip(roots, m))
    outer = (Q(1, 2),) * 3
    edges = {(0,4): pendant, (1,5): pendant, (4,5): f,
             (4,6): r, (5,6): r, (6,7): span, (2,7): outer, (3,7): outer}
    for triple in edges.values():
        assert all(0 < x*y < z < 1 for x,y,z in permutations(triple))
    data = distribution(edges, [((4,6), (5,6))],
                        lambda u: transition((1,) + u, pi, phi), (0,1,2,3), pi)
    expected = ('single triangle', canonical(0,1,2,3))
    for u, v in [(1,0), (Q(3,5),Q(4,5)), (Q(5,13),Q(12,13))]:
        modes = (phi[0], tuple(u*x+v*y for x,y in zip(phi[1],phi[2])),
                 tuple(u*y-v*x for x,y in zip(phi[1],phi[2])), phi[3])
        norms = basis_norms(pi, modes)
        assert norms == (1,1,1,1)
        for a,b in combinations(range(4),2):
            target = k*k if (a,b) == (0,1) else (Q(1,4) if (a,b) == (2,3) else k*k/2)
            for i in range(1,4):
                for j in range(1,4):
                    assert moment(data,modes,(a,b),(i,j)) == (target if i == j else 0)
        T = transform(data, modes)
        C = triples(pi, modes)
        assert decode(T, norms, C) == expected
        assert triple_flags(T, norms, C) == {(0,1,2), (0,1,3)}
        for order in permutations(range(4)):
            assert (edge_witness(T, order, 4) is None) == (canonical(*order) == expected[1])
        if u*v:
            assert u*v*(f[0]-f[1]) != 0
    print("The rotated stationary bases give the same trinet and quartet verdicts.")


if __name__ == "__main__":
    check()
