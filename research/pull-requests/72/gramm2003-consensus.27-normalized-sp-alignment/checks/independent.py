"""Independent full-state SP oracle against duplicate-compressed band search.

The full oracle keeps every input copy and never uses the normalization theorem.
The second calculation aggregates multiplicities and discards band-exterior states.
All arithmetic is exact. This is finite validation, not a proof of the algorithm.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
import json


def oracle(words, weights=None, band=None):
    q = len(words)
    if not q:
        return 0
    weights = weights or [1] * q
    lengths = tuple(map(len, words))
    masks = [tuple(i for i in range(q) if m >> i & 1) for m in range(1, 1 << q)]

    @lru_cache(None)
    def solve(pos):
        if pos == lengths:
            return 0
        best = 10**9
        for chosen in masks:
            if any(pos[i] == lengths[i] for i in chosen):
                continue
            nxt = tuple(pos[i] + (i in chosen) for i in range(q))
            if band is not None and any(abs(nxt[i] - nxt[0]) > band for i in range(q)):
                continue
            col = tuple(words[i][pos[i]] if i in chosen else '-' for i in range(q))
            cost = sum(weights[i]*weights[j]*(col[i] != col[j]) for i, j in combinations(range(q), 2))
            best = min(best, cost + solve(nxt))
        return best
    return solve((0,) * q)


def run():
    words = ['', '0', '1', '00', '01', '10', '11']
    inputs = bands = 0
    for m in range(2, 6):
        for sample in combinations_with_replacement(words, m):
            exact = oracle(sample)
            multiplicities = Counter(sample)
            unique = tuple(multiplicities)
            weights = list(multiplicities.values())
            compressed = oracle(unique, weights)
            assert compressed == exact, (sample, exact, compressed)
            q = len(unique)
            B = exact // (m - 1)
            assert q <= 2 * B + 1, (sample, exact, q, B)
            if q > 1:
                inter = sum(weights[i]*weights[j] for i,j in combinations(range(q),2))
                assert 2*inter >= q*(m-1)
                assert inter <= exact
            for K in range(max(0, exact-2), exact+3):
                B = K // (m - 1)
                bounded = oracle(unique, weights, B)
                assert (bounded <= K) == (exact <= K), (sample,K,exact,bounded)
                if exact <= K:
                    assert bounded == exact
                bands += 1
            inputs += 1
    # A whole class is replaced by its best external-cost member; existing
    # synchronized classes remain synchronized. Enumerate arbitrary gapped rows.
    normalizations = 0
    padded = list(map(''.join, product('-01', repeat=2)))
    def score(rows):
        return sum(sum(a!=b for a,b in zip(rows[i],rows[j])) for i,j in combinations(range(len(rows)),2))
    for m in (3,4):
        for rows0 in product(padded, repeat=m):
            rows=list(rows0)
            sources=[r.replace('-','') for r in rows]
            before=score(rows)
            for word in dict.fromkeys(sources):
                ids=[i for i,s in enumerate(sources) if s==word]
                if len(ids)<2:
                    continue
                outside=[j for j in range(m) if j not in ids]
                best=min(ids,key=lambda i:sum(sum(a!=b for a,b in zip(rows[i],rows[j])) for j in outside))
                old=score(rows)
                replacement=rows[best]
                for i in ids:rows[i]=replacement
                assert score(rows)<=old
            assert [r.replace('-','') for r in rows]==sources
            assert score(rows)<=before
            assert all(rows[i]==rows[j] for i,j in combinations(range(m),2) if sources[i]==sources[j])
            normalizations+=1
    return {'full_original_vs_weighted_optima':inputs,'budget_band_decisions':bands,'arbitrary_matrix_normalizations':normalizations}

if __name__=='__main__':
    print(json.dumps(run(),sort_keys=True,indent=2))
