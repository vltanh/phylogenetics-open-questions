"""Replay the optional spectral partition on exact rational F examples."""
from fractions import Fraction as Q
from math import comb
import numpy as np
from taxon_splits import decode_f, spectral_partition, spectral_proxy
from verify import error_bounds, forward, make_network, template


def spectral_fixtures():
    for n in range(4,12):
        for size in range(2,n-1):
            side = frozenset(range(1,size+1))
            # The single internal split can have any positive coalescent length.
            f = forward(n, [(Q(1), {side: Q(1,2)})])
            observed, gap = spectral_partition(f)
            assert observed in (side, frozenset(range(n))-side)
            assert gap > 0
            # Competition from a compatible split with much smaller weight.
            if size > 2:
                second = frozenset(range(1,size))
                first, small = Q(1,1000), Q(1,10**7)
                a,b = size,n-size
                leading = first*Q(n*(a-1)*(b-1),3)
                remainder = Q(2*(n-1)*comb(n-2,2),3)*first*small
                other = small*Q(n*(a-2)*b,3)
                radius = remainder + other
                smallest_sq = min(Q(b,a*n),Q(a,b*n))
                assert radius < leading
                assert radius**2 < smallest_sq*(leading-radius)**2
                f = forward(n, [(Q(1), {side:first, second:small})])
                observed, gap = spectral_partition(f)
                assert observed in (side, frozenset(range(n))-side)
                assert gap > 0

    side = frozenset({1, 2})
    f = forward(4, [(Q(1), {side: Q(3, 5)})])
    r, signal = Q(2, 25), Q(4, 5)
    ratio_sq = (3*r/(signal - 3*r))**2
    assert ratio_sq < Q(1, 4) <= 2*ratio_sq
    f[0][2] += r
    f[2][0] += r
    observed, gap = spectral_partition(f)
    assert gap > 0 and observed in (side, frozenset(range(4))-side)


def canonical_decoding(matrix, threshold):
    cuts, cycles = decode_f(matrix, threshold)
    return cuts, sorted([(tuple(map(min, c)), h) for c, h in cycles])


def check_truncation():
    for lengths, extra, target_rank in (((4,), False, 1), ((5,), False, 3),
                                        ((4,4), False, 3), ((5,5), False, 5),
                                        ((5,5,5), False, 8)):
        n, _, _, trees = make_network(lengths, extra, Q(1,10**6))
        if n == 4:
            trees = [(Q(1,2), {next(iter(s)): Q(4,5)}) for _, s in trees]
        f = forward(n, trees)
        P, _ = error_bounds(n, trees)
        weights = template(n, trees)[1]
        smallest = min(weights.values())
        assert 4*P < smallest
        expected = canonical_decoding(f, smallest/2)
        real = np.asarray(f, dtype=float)
        eps = 1e-12
        for rank in range(n):
            proxy, L, shift, rho, u = spectral_proxy(f, rank)
            assert np.array_equal(proxy, proxy.T) and not proxy.diagonal().any()
            assert np.max(np.abs(proxy-real)) <= L+eps
            assert u.shape == (n,rank)
            assert np.allclose(u.T @ u, np.eye(rank), rtol=0, atol=eps)
            for i in range(n):
                for j in range(i):
                    assert abs(proxy[i,j]+shift+np.dot(rho,(u[i]-u[j])**2)/2) < eps
            if rank >= n-2:
                assert L == 0
            if rank >= target_rank:
                assert 4*(float(P)+L+eps) < float(smallest)
                assert canonical_decoding(proxy, float(smallest)/2) == expected
            if n == 4 and rank == 1:
                assert rho[0] < 0 and abs(rho[0]+0.8) < eps and L < eps
            if rank == target_rank:
                print(f"Recovered cycles {lengths} at rank {rank}, radius {L:.5g}")


if __name__ == "__main__":
    spectral_fixtures()
    check_truncation()
