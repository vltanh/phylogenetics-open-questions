#!/usr/bin/env python3
"""Exact rational checks; finite tests supplement, not replace, the proofs."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import json

counts = {}
def checked(name, condition):
    assert condition, name
    counts[name] = counts.get(name, 0) + 1

qmap = {3: 0, 12: 0, 5: 1, 10: 1, 9: 2, 6: 2}

@lru_cache(None)
def literal_root(parts, q, lam):
    """Actual lineage partitions, pair rates, and root-suppressed pendant reward."""
    if len(parts) == 1:
        return tuple(F(int(i == q)) for i in range(3))
    singleton = sum(p.bit_count() == 1 for p in parts)
    # With two clusters, a singleton's ancestral edge appears on both sides
    # of the suppressed root. Two size-two clusters contribute no pendant edge.
    reward = 2 * singleton if len(parts) == 2 else singleton
    rate = F(len(parts) * (len(parts) - 1), 2)
    ans = [F(0)] * 3
    for a, b in combinations(range(len(parts)), 2):
        m = parts[a] | parts[b]
        nq = qmap[m] if q == -1 else q
        new = tuple(sorted([p for i, p in enumerate(parts) if i not in (a, b)] + [m]))
        value = literal_root(new, nq, lam)
        for i in range(3):
            ans[i] += value[i] / (rate + lam * reward)
    return tuple(ans)

def masses(k, z, g=F(1)):
    b = g * z / (k * (k + 2))
    c = g * (1 - z) / k**2
    return (b + c, b, b)

def score(m, a, p):
    return tuple(sum(m[j] * (a * int(i == j) + (1 - a) * p[i])**2
                     for j in range(3)) for i in range(3))

def gap(a, p, r, theta):
    C = a*a + F(2, 3) * a * (1-a) * (2*p+r)
    D = (p-r) * (F(2, 3) * a * (1-a) + (1-a)**2 * (p+r))
    return C * theta + D

for lam in map(F, range(7)):
    k = 1 + 2 * lam
    root4 = literal_root((1, 2, 4, 8), -1, lam)
    checked('literal_root_moments', root4 == (1/(k*(k+2)),) * 3)
    root3 = literal_root((3, 4, 8), 0, lam)
    checked('literal_root_moments', root3 == (1/k, F(0), F(0)))
    root2 = literal_root((3, 12), 0, lam)
    checked('literal_root_moments', root2 == (F(1), F(0), F(0)))
    for u, v in product([F(1), F(1,2), F(1,3), F(2,3), F(3,4)], repeat=2):
        Iu, Iv = (1-u)/k, (1-v)/k
        balanced = tuple(Iu*Iv*root2[i] + (Iu*v+u*Iv)*root3[i] + u*v*root4[i]
                         for i in range(3))
        checked('balanced_histories', balanced == masses(k, u*v))
        # Before root the three possible first merger pairs have separate
        # integrated density (1-v)/(k+2); each has root remainder 1/k.
        alts = u * ((1-v)/(k+2)/k + v*root4[1])
        caterpillar = (Iu/k+alts, alts, alts)
        checked('caterpillar_histories', caterpillar == masses(k, u))

for a in [F(i, 10) for i in range(11)]:
    for i in range(9):
        for j in range(9-i):
            p = (F(i,8), F(j,8), F(8-i-j,8))
            for true in range(3):
                col = [a*int(out == true)+(1-a)*p[out] for out in range(3)]
                checked('channel_probabilities', sum(col) == 1 and all(0 <= v <= 1 for v in col))
            for theta in [F(i,10) for i in range(11)]:
                m = ((1+2*theta)/3, (1-theta)/3, (1-theta)/3)
                s = score(m,a,p)
                for rival in (1,2):
                    checked('calibrated_gap', s[0]-s[rival] == gap(a,p[0],p[rival],theta))
            for k, q in product([F(1),F(3),F(5),F(9)], [F(1,2),F(2,3),F(3,4)]):
                m = masses(k,q**int(k))
                Z = sum(m)
                eta = (m[0]-m[1])/Z
                checked('tilted_mass_normalization', eta >= 1-q)
                s = score(m,a,p)
                for rival in (1,2):
                    checked('hybrid_gap', s[0]-s[rival] == Z*gap(a,p[0],p[rival],eta))
                    if gap(a,p[0],p[rival],1-q) > 0:
                        checked('support_preservation', s[0]-s[rival] > 0)

p = (F(0),F(2,3),F(1,3))
base = (F(2,3),F(1,6),F(1,6))
ss = score(base,F(1,2),p)
hh = score(masses(F(3),F(1,8),F(1,2)),F(1,2),p)
checked('rescue', ss == (F(1,6),F(5,24),F(7,72)))
checked('rescue', hh == (F(19,1440),F(239,25920),F(89,25920)))
checked('rescue', ss[1] > ss[0] and hh[0] > max(hh[1:]))
support = [F(2,3)*score(base,F(1),p)[i]+F(1,3)*score(base,F(0),p)[i] for i in range(3)]
hybrid = [F(2,3)*score(masses(F(5),F(1,32),F(1,4)),F(1),p)[i]+
          F(1,3)*score(masses(F(3),F(1,8),F(1,2)),F(0),p)[i] for i in range(3)]
checked('rate_dependence_reversal', support == [F(4,9),F(7,27),F(4,27)])
checked('rate_dependence_reversal', hybrid == [F(37,5600),F(5009,544320),F(1313,544320)])
checked('rate_dependence_reversal', hybrid[0]-hybrid[1] == F(-1009,388800))
checked('rate_dependence_reversal', support[0] > max(support[1:]) and hybrid[1] > max(hybrid[0],hybrid[2]))

# Literal finite-quartet objective and score perturbations.
for n in range(1,7):
    scores = [(F(i+2), F(i+1), F(i)) for i in range(n)]
    best = sum(x[0] for x in scores)
    for assignment in product(range(3), repeat=n):
        if assignment == (0,)*n:
            continue
        checked('finite_objective', sum(scores[i][assignment[i]] for i in range(n)) < best)

report = {'exact_checks': counts, 'total':sum(counts.values()),
          'rescue_support':list(map(str,ss)), 'rescue_hybrid':list(map(str,hh)),
          'correlated_support':list(map(str,support)), 'correlated_hybrid':list(map(str,hybrid)),
          'status':'passed', 'proof_status':'finite exact checks supplement the general proof'}
print(json.dumps(report,indent=2))
(Path(__file__).with_name('verification.json')).write_text(json.dumps(report,indent=2)+'\n')
