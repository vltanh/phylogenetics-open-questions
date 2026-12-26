"""Exact joint counts under the PDA model and rigorous random-tree limit bounds."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from math import comb, factorial


def attachments(r, last, k):
    """Number of ways to add k plane skeleton nodes to a core with r nodes."""
    free = r + 1 - 2*last
    return sum(comb(last, double) * 2**(last-double)
               * comb(free, k-last-double)
               for double in range(last+1) if 0 <= k-last-double <= free)


def pda_counts(n):
    """Return {(cherries, diameter): number of rooted leaf-labeled trees}."""
    if n < 2:
        raise ValueError("At least two taxa are required")
    N = n-1
    states = [defaultdict(Counter) for _ in range(N+1)]
    states[1][1][0] = 1
    for r in range(1, N):
        for last, deficits in states[r].items():
            for k in range(last, min(r+1, N-r)+1):
                ways = attachments(r, last, k)
                target = states[r+k][k]
                for old, multiplicity in deficits.items():
                    target[old+comb(k, 2)] += ways*multiplicity
    counts = {}
    for c, deficits in states[N].items():
        for penalty, ways in deficits.items():
            count, remainder = divmod(ways*factorial(n), 2**N)
            assert remainder == 0
            counts[c, comb(N, 2)-penalty] = count
    assert sum(counts.values()) == factorial(2*N)//(2**N*factorial(N))
    return counts


def limit_intervals(height=6):
    """Exact rational enclosures for lim D / binom(n-1, 2)."""
    if height < 1:
        raise ValueError("Use at least one positive height")
    pda, yule = [], []
    cdf = F(1, 2)

    @cache
    def bst(k, h):
        if not k:
            return F(1)
        if k >= 2**h:
            return F(0)
        return sum(bst(i, h-1)*bst(k-1-i, h-1) for i in range(k))/k

    last_yule = F(0)
    for h in range(1, height+1):
        following = (1+cdf*cdf)/2
        pda.append(2*(following-cdf))
        cdf = following
        yule_cdf = sum(F(2, (k+1)*(k+2))*bst(k, h) for k in range(1, 2**h))
        yule.append(yule_cdf - last_yule)
        last_yule = yule_cdf
    result = {}
    for name, pmf in (("PDA", pda), ("Yule", yule)):
        upper = 1 - sum(p*p for p in pmf)
        tail = 1 - sum(pmf)
        # Monotonicity of height widths also holds in the limit.
        lower = upper - tail * min(tail, pmf[-1])
        result[name] = lower, upper
    return result


if __name__ == "__main__":
    import argparse
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--taxa", type=int, default=12)
    p.add_argument("--cherries", type=int, default=4)
    p.add_argument("--height", type=int, default=6)
    args = p.parse_args()
    counts = pda_counts(args.taxa)
    print("diameter,trees")
    for (c,d), count in sorted(counts.items()):
        if c == args.cherries:
            print(f"{d},{count}")
    for name, (lo,hi) in limit_intervals(args.height).items():
        scale = 10**6
        # Integer floor and ceiling give outward rounding.
        left, right = (lo*scale).__floor__(), (hi*scale).__ceil__()
        print(f"{name} limit in [{left//scale}.{left%scale:06d}, "
              f"{right//scale}.{right%scale:06d}]")
