"""Exact Bernstein certificates for all ranked clock trees up to a chosen size.

Run python3 clock_certificates.py --max-leaves 8. Requires Python 3 and NumPy.
"""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb, lcm
import numpy as np


@lru_cache(None)
def ranked_trees(leaves):
    """Grow ranked, non-plane binary trees by splitting a leaf in the last epoch."""
    if leaves == 1:
        return ((),)

    def grow(tree):
        if not tree:
            yield (leaves - 2, (), ())
        else:
            rank, a, b = tree
            for x, y in [(a, b), (b, a)]:
                for changed in grow(x):
                    yield (rank, *sorted((changed, y)))

    return tuple(sorted({tree for old in ranked_trees(leaves-1) for tree in grow(old)}))


class ClockCheck:
    """Polynomial messages carry the per-specific-set probabilities, scaled by r per edge."""
    def __init__(self, r):
        self.r = r
        labels = range(1, 1 << r)
        def orbit(mask):
            return 2*(mask.bit_count()-1) + (mask & 1)
        entries = Counter((orbit((a & b) or (a | b)), orbit(a), orbit(b))
                          for a, b in product(labels, repeat=2))
        orbit_size = Counter(orbit(a) for a in labels)
        self.merge_terms = [[] for _ in range(2*r)]
        for (out, a, b), count in entries.items():
            coefficient, rem = divmod(count, orbit_size[out])
            assert rem == 0
            self.merge_terms[out].append((a, b, coefficient))
        self.scale = lcm(*range(1, r+1))
        self.payoff = [self.scale // k * comb(r-1, k-1) for k in range(1, r+1)]

    def power_coefficients(self, tree, n):
        r = self.r
        degrees = tuple(range(2, n+1))
        shape = tuple(d+1 for d in degrees)
        strides = [1]
        for radix in shape[:-1]:
            strides.append(strides[-1]*radix)
        zero = [0]*(2*r)

        def stem(poly, code):
            result = {}
            for key, values in poly.items():
                base = result.setdefault(key, zero.copy())
                slope = result.setdefault(key + code, zero.copy())
                for k in range(1, r+1):
                    j = 2*(k-1)
                    # Averaging over the hidden state of the child.
                    mean = k*values[j+1] + (r-k)*values[j]
                    base[j] += mean
                    base[j+1] += mean
                    slope[j] += r*values[j]-mean
                    slope[j+1] += r*values[j+1]-mean
            return result

        def branch(node, parent_rank):
            if not node:
                values = zero.copy()
                values[1] = 1
                return stem({0: values}, sum(strides[parent_rank:]))
            rank, a, b = node
            p = branch(a, rank)
            q = branch(b, rank)
            result = {}
            for u, left in p.items():
                for v, right in q.items():
                    target = result.setdefault(u+v, zero.copy())
                    for j, terms in enumerate(self.merge_terms):
                        target[j] += sum(c*left[i]*right[k] for i,k,c in terms)
            return result if parent_rank is None else stem(result, sum(strides[parent_rank:rank]))

        poly = branch(tree, None)
        coeff = np.zeros(shape, dtype=object, order='F')
        flat = coeff.ravel(order='F')
        for code, values in poly.items():
            flat[code] = sum(w*p for w,p in zip(self.payoff, values[1::2]))
        unit = self.scale*r**(2*n-3)
        flat[0] -= unit
        flat[sum(strides)] -= (r-1)*unit
        return coeff

    def check(self, tree, n):
        coeff = self.power_coefficients(tree, n)
        # Multiply the gap after t = x/(1+x) by the positive denominator.
        # Integer numerator of each Bernstein coefficient; corners follow by continuity.
        for axis, d in enumerate(range(2, n+1)):
            col = np.swapaxes(coeff, 0, axis)
            original = col.copy()
            for k in range(d+1):
                col[k] = sum(comb(d-i, k-i)*original[i] for i in range(k+1))
        return min(coeff.flat), sum(c < 0 for c in coeff.flat)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--max-leaves',type=int,default=8)
    p.add_argument('--states',nargs='+',type=int,default=[6,7,8])
    args = p.parse_args()
    # Check the power-basis coefficients against a separate derivation on a tripod.
    # Here epoch retentions are y and z, and the direct edge has retention y*z.
    for r in set(args.states) | {9}:
        checker = ClockCheck(r)
        coeff = checker.power_coefficients(ranked_trees(3)[0], 3)
        scaled = np.zeros((3, 4), dtype=object)
        unit = checker.scale*r**2*(r-1)
        # Multiply the polynomial by 6 to avoid fractional coefficients.
        for (iy, iz), val in {(1,1): 3, (1,2): 2-r, (1,3): r-5,
                              (2,2): 4*(r-2), (2,3): -4*(r-2)}.items():
            scaled[iy, iz] = unit * val
        assert np.array_equal(6*coeff, scaled)
    for r in args.states:
        checker = ClockCheck(r)
        for n in range(2, args.max_leaves+1):
            trees = ranked_trees(n)
            for tree in trees:
                least, bad = checker.check(tree, n)
                if bad:
                    raise ValueError((r, n, tree, least, bad))
            print(f'{r} states, {n} leaves: all {len(trees)} ranked shapes certified', flush=True)


if __name__ == '__main__':
    main()
