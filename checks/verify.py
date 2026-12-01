"""Independent rational risk comparisons and enumeration of unrooted topology classes."""
from functools import lru_cache
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import random
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from mode_loss import evaluate


def subsets(labels):
    for k in range(1, len(labels)+1):
        yield from combinations(labels, k)


def explicit(L, i, gamma):
    n = len(L[0])
    worst = None
    for s in subsets(range(n)):
        if i not in s:
            continue
        p = [gamma*(y == i) + (1-gamma)*F(y in s, len(s)) for y in range(n)]
        risks = [sum(a*b for a,b in zip(row,p,strict=True)) for row in L]
        regret = risks[i]-min(risks)
        worst = regret if worst is None else max(regret,worst)
    return worst


@lru_cache(None)
def rooted(mask):
    if mask.bit_count() == 1:
        return (frozenset(),)
    forest = []
    v = (mask-1) & mask
    while v:
        if v & -mask:
            for a,b in product(rooted(v),rooted(mask^v)):
                forest.append(a|b|{mask})
        v = (v-1) & mask
    return tuple(forest)


def positive_budgets(truths, reports, cap):
    diagonal_costs = {min(cap,len(t^s)) for t,s in combinations(truths,2)}
    if len(diagonal_costs) != 1:
        return False
    c, = diagonal_costs
    return all(sum(max(0,c-min(cap,len(t^s))) for s in truths) <= c for t in reports)


def main():
    rng = random.Random(42)
    cases = 0
    for n in range(2,7):
        for count in range(10):
            h = [rng.randrange(-3,4) for _ in range(n)]
            c = rng.randrange(6)
            L = [[h[y]+c*(y!=i) for y in range(n)] for i in range(n)]
            L.extend([[h[y]+rng.randrange(-1,8) for y in range(n)] for _ in range(2)])
            if count % 2:
                L[0][1] += 1
            verdict = all(explicit(L,i,F(0)) == 0 for i in range(n))
            for i in range(n):
                for margin in [F(0),F(2,7),F(1)]:
                    answer = evaluate(L,i,margin)
                    p = list(map(F,answer["posterior"]))
                    assert sum(p) == 1 and min(p) >= 0
                    assert all(p[i] >= v+margin for j,v in enumerate(p) if j != i)
                    risks = [sum(t*v for t,v in zip(row,p,strict=True)) for row in L]
                    assert F(answer["regret"]) == explicit(L,i,margin) == risks[i]-min(risks)
                    assert risks[i]-risks[answer["competitor"]] == F(answer["regret"])
                    assert answer["universal_mode"] == verdict
                    cases += 1
    sizes = []
    for n in [4,5,6]:
        mask = (1 << (n-1))-1
        binary = {t - {mask} for t in rooted(mask)}
        trees = {frozenset(s) for b in binary for k in range(len(b)+1)
                 for s in combinations(b,k)}
        sizes.append((n,len(binary),len(trees)))
        for cap in map(F, ("1/2","1","4/3","3/2","5/3","2","5/2","4")):
            assert positive_budgets(binary,trees,cap) == (cap<=F(3,2))
            assert positive_budgets(binary,binary,cap) == (n==4 or cap<=2)
            assert positive_budgets(trees,trees,cap) == (cap<=1)
    print(cases,"exact matrix/margin cases; 72 full tree-space regime checks:",sizes)


if __name__ == "__main__":
    main()
