"""Integer CFN probabilities and brute-force parsimony on every unrooted tree through six tips."""
from fractions import Fraction
from itertools import combinations


def edge(a, b):
    return min(a, b), max(a, b)


def trees(n):
    first = n
    built = [frozenset(edge(i, first) for i in range(3))]
    for leaf in range(3, n):
        v = first + leaf - 2
        built = [(e - {(a,b)}) | {edge(a,v),edge(b,v),edge(leaf,v)}
                 for e in built for a,b in sorted(e)]
    return built


def splits(n, edges):
    adj = [[] for _ in range(2*n-2)]
    for a,b in edges:
        adj[a].append(b)
        adj[b].append(a)
    def side(v, parent):
        return 1 << v if v < n else sum(side(w,v) for w in adj[v] if w != parent)
    full = (1 << n)-1
    return frozenset(min(d,full^d) for a,b in edges if (d:=side(a,b)))


def restricted_splits(profile, mask, full):
    result = set()
    for x in profile:
        y = x & mask
        z = (full ^ x) & mask
        if y.bit_count() >= 2 and z.bit_count() >= 2:
            result.add(min(y,z))
    return result


def are_tbr(t, u, full):
    # Cutting a common split must give the same unrooted induced trees on both parts.
    return any(all(restricted_splits(t,m,full) == restricted_splits(u,m,full)
                   for m in (a, full^a)) for a in t & u)


def scores_and_pattern_weights(n, edges, den):
    e = 2*n-3
    scores, weights = [], []
    factors = [(den-1)**(e-i) for i in range(e+1)]
    for leaves in range(1 << n):
        changes = []
        for inner in range(1 << (n-2)):
            mask = leaves | inner << n
            changes.append(sum(((mask>>a)^(mask>>b)) & 1 for a,b in edges))
        scores.append(min(changes))
        weights.append(sum(factors[c] for c in changes))
    assert sum(weights) == 2 * den**e
    return scores, weights


def run(den):
    for n in range(4,7):
        full = (1<<n)-1
        ts = trees(n)
        profile = [splits(n,t) for t in ts]
        assert len(set(profile)) == len(ts)
        rows = [scores_and_pattern_weights(n,t,den) for t in ts]
        for i,j in combinations(range(len(ts)),2):
            if not are_tbr(profile[i],profile[j],full):
                continue
            for g,h in ((i,j),(j,i)):
                sg,wg = rows[g]
                sh,_ = rows[h]
                d = [b-a for a,b in zip(sg,sh)]
                assert max(map(abs,d)) <= 1
                delta = Fraction(sum(w*x for w,x in zip(wg,d)),sum(wg))
                assert delta >= Fraction(1,2*den)
                tilt = Fraction(sum(w * (4 if x>0 else 9 if x<0 else 6)
                                    for w,x in zip(wg,d)),6*sum(wg))
                assert tilt <= 1-Fraction(1,8*den)
    print(f"All TBR comparisons pass the score, mean and exponential moment bounds at p=1/{den}.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python with assertions enabled")
    for den in (96,400000):
        run(den)
