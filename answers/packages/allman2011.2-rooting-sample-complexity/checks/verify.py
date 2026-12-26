"""Independent exact Kingman-history and finite-experiment checks (standard library)."""

from collections import defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb
import json
from pathlib import Path

from root_test import CHERRIES, SWAP, exact_risk, law, sufficient_counts


def canonical(tree):
    if isinstance(tree, int):
        return tree
    return tuple(sorted(map(canonical, tree), key=repr))


def canonical_forest(forest):
    return tuple(sorted(forest, key=repr))


@lru_cache(None)
def lineages(k, j, q):
    """Exact pure-death transition Pr(k lineages -> j), from exponential races.

    This calculation uses the distinct generator eigenvalues C(i,2), not any
    of the fifteen probabilities being checked.
    """
    rates = {i: comb(i, 2) for i in range(j, k+1)}
    prefactor = F(1)
    for i in range(j+1, k+1):
        prefactor *= rates[i]
    ans = F(0)
    for i in range(j, k+1):
        denominator = 1
        for h in range(j, k+1):
            if h != i:
                denominator *= rates[h]-rates[i]
        ans += q**rates[i]/denominator
    return prefactor*ans


@lru_cache(None)
def histories(forest, j):
    """Count every allowed ordered sequence of uniformly chosen merging pairs."""
    if len(forest) == j:
        return {forest: 1}
    ans = defaultdict(int)
    for a, b in combinations(range(len(forest)), 2):
        merged = canonical((forest[a], forest[b]))
        nxt = canonical_forest([t for i, t in enumerate(forest) if i not in (a, b)] + [merged])
        for final, n in histories(nxt, j).items():
            ans[final] += n
    return dict(ans)


def evolve(dist, q):
    result = defaultdict(F)
    for forest, weight in dist.items():
        k = len(forest)
        for j in range(1, k+1):
            total_histories = 1
            for h in range(j+1, k+1):
                total_histories *= comb(h, 2)
            probability = lineages(k, j, q)/total_histories
            if probability == 0 or weight == 0:
                continue
            for final, count in histories(forest, j).items():
                result[final] += weight*probability*count
    return result


def introduce(dist, leaf):
    return {canonical_forest((*forest, leaf)): weight for forest, weight in dist.items()}


def splits(tree):
    all_leaves = frozenset(range(5))
    answer = set()

    def walk(t):
        if isinstance(t, int):
            return frozenset([t])
        leaves = walk(t[0]) | walk(t[1])
        if len(leaves) == 2:
            answer.add(tuple(sorted(leaves)))
        if len(leaves) == 3:
            answer.add(tuple(sorted(all_leaves-leaves)))
        return leaves
    walk(tree)
    assert len(answer) == 2
    return frozenset(answer)


def msc(X, Y, Z, swapped=False):
    d, e = (4, 3) if swapped else (3, 4)
    dist = evolve({(0, 1): F(1)}, X)
    dist = evolve(introduce(dist, 2), Y)
    dist = evolve(introduce(dist, d), Z)
    dist = evolve(introduce(dist, e), F(0))
    unrooted = defaultdict(F)
    for forest, p in dist.items():
        assert len(forest) == 1
        unrooted[splits(forest[0])] += p
    return tuple(unrooted[frozenset(pair)] for pair in CHERRIES)


def dec(q):
    return Decimal(q.numerator)/Decimal(q.denominator)


def affinity(p, q):
    return sum((dec(a*b).sqrt() for a, b in zip(p, q)), Decimal(0))


def run():
    model_checks = 0
    for X, Y, Z in product((F(1, 5), F(1, 2), F(4, 5)), repeat=3):
        p, q = law(X, Y, 1-Z**6)
        assert msc(X, Y, Z) == p
        assert msc(X, Y, Z, swapped=True) == q
        assert sum(p) == sum(q) == 1 and min(p) > 0 and min(q) > 0
        assert all(SWAP[SWAP[i]-1] == i+1 for i in range(15))
        assert sum(abs(a-b) for a,b in zip(p,q))/2 == X*Y**3*(1-Z**6)/6
        model_checks += 2
    algebra_checks = 0
    for X, Y, r in product((F(1, 100), F(1, 3), F(9, 10), F(1)), repeat=3):
        p, q = law(X, Y, r)
        a, b, c, d = p[1], p[2], p[4], p[5]
        gap, eps, k = X*Y**3*r/18, X*Y**5*r*r, X*Y
        assert b-a == d-c == gap
        assert k/18 <= c <= a and d <= k/6
        assert 324*gap*gap == k*eps
        beta = affinity(p,q)
        deficit = (dec(b).sqrt()-dec(a).sqrt())**2 + 2*(dec(d).sqrt()-dec(c).sqrt())**2
        assert abs(1-beta-deficit) < Decimal('1e-65')
        assert dec(eps/108) <= deficit <= dec(eps/24)
        algebra_checks += 1
    experiment_checks = 0
    X, Y, Z = F(2, 3), F(3, 4), F(1, 2)
    r = 1-Z**6
    p,q = law(X,Y,r)
    beta=affinity(p,q)
    for m in range(4):
        exact=F(0)
        left_error=F(0)
        right_error=F(0)
        for sample in product(range(15),repeat=m):
            pp=qq=F(1)
            for i in sample:
                pp*=p[i];qq*=q[i]
            exact+=min(pp,qq)/2
            da,dc=sufficient_counts(i+1 for i in sample)
            assert pp/qq == (p[2]/p[1])**da * (p[5]/p[4])**dc
            choose_right=F(1) if pp<qq else F(0) if pp>qq else F(1,2)
            left_error+=pp*choose_right
            right_error+=qq*(1-choose_right)
        assert exact==left_error==right_error==exact_risk(X,Y,r,m)
        assert beta**(2*m)/4 <= dec(exact)+Decimal('1e-65')
        assert dec(exact) <= beta**m/2+Decimal('1e-65')
        experiment_checks += 15**m
    table=[]
    for denominator in (2,4,8,16):
        p,q=law(F(1,2),F(1,denominator),F(63,64))
        beta=affinity(p,q)
        lower=(Decimal('0.2').ln()/(2*beta.ln()))
        upper=(Decimal('0.1').ln()/beta.ln())
        table.append({'Y':f'1/{denominator}','affinity':str(beta),
                      'necessary_genes_for_error_0.05':int(lower.to_integral_value(rounding='ROUND_CEILING')),
                      'sufficient_genes_for_error_0.05':int(upper.to_integral_value(rounding='ROUND_CEILING'))})
    result={'exact_MSC_models':model_checks,'rational_parameter_checks':algebra_checks,
            'full_ordered_samples_checked':experiment_checks,'bound_table':table,
            'Lean':'source reviewed; compilation and kernel checks not run'}
    output=Path(__file__).with_name('results.json')
    output.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))


if __name__=='__main__':
    with localcontext() as context:
        context.prec=80
        run()
