#!/usr/bin/env python3
"""Independent actual-subset oracles for the recurrence and nonlinear moments."""
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import combinations
from math import comb
from pathlib import Path
import random
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from algorithm import Tree, partition, moments, mean_variance, dec, example, from_json


def flatten(t, counter=None):
    """Return (node, descendant individual ID set) without using the DP."""
    if counter is None:
        counter = [0]
    if t.left is None:
        ids = frozenset(range(counter[0], counter[0] + t.count))
        counter[0] += t.count
        return ids, [(t, ids)]
    a, x = flatten(t.left, counter)
    b, y = flatten(t.right, counter)
    return a | b, [(t, a | b)] + x + y


def brute(t, m, factor):
    ids, edges = flatten(t)
    total = 0
    for selected in combinations(ids, m):
        selected = frozenset(selected)
        value = 1
        for node, below in edges:
            value *= factor(node, len(selected & below))
        total += value
    return total


def clock_tree(rng, h=Fraction(1), leaves=4):
    if leaves == 1:
        return Tree(h, rng.randint(0, 3))
    stem = h * Fraction(rng.randint(0,2), 4)
    left_size = rng.randint(1, leaves-1)
    return Tree(stem, 0, clock_tree(rng, h-stem, left_size),
                clock_tree(rng, h-stem, leaves-left_size))


def verify():
    rng = random.Random(20261129)
    exact_cases = nonlinear_cases = normalization_cases = 0
    with localcontext() as ctx:
        ctx.prec = 70
        for _ in range(36):
            t = clock_tree(rng, Fraction(rng.randint(1,5),2), rng.randint(1,5))
            if not 1 <= t.population <= 11:
                continue
            n = t.population
            for m in range(n+1):
                # Signed rational responses test a stronger algebraic statement than positivity.
                factor = lambda node,k: Fraction((3*k + node.length.numerator) % 7 - 2,
                                                 node.length.denominator + k + 1)
                got = partition(t,m,factor)[m]
                want = brute(t,m,factor)
                assert got == want, (t,m,got,want)
                exact_cases += 1
                assert partition(t,m,lambda node,k: Fraction(1))[m] == comb(n,m)
                normalization_cases += 1
                if not m:
                    continue
                height = dec(t.depths()[0])
                ids, edges = flatten(t)
                values, entropies = [], []
                for selected in combinations(ids,m):
                    selected = frozenset(selected)
                    entropy = Decimal(0)
                    lineage = Fraction(0)
                    for node,below in edges:
                        k = len(selected & below)
                        lineage += node.length * k
                        if k:
                            p = Decimal(k)/Decimal(m)
                            entropy -= dec(node.length)*p*p.ln()/height
                    assert lineage == t.depths()[0]*m
                    values.append(height*entropy.exp())
                    entropies.append(entropy)
                raw = moments(t,m,(-1,Decimal('0.5'),1,2),precision=70)
                for s in (-1,Decimal('0.5'),1,2):
                    want = sum((dec(s)*v.ln()).exp() for v in values)/len(values)
                    got = raw[str(s)]
                    assert abs(want-got) < Decimal('1e-60')*max(abs(want),1),(m,s,want,got)
                    nonlinear_cases += 1
                mean,var = mean_variance(t,m,precision=70)
                directvar = sum((v-mean)**2 for v in values)/len(values)
                assert abs(var-directvar) < Decimal('1e-60')*max(abs(directvar),1)
                prof = height*(sum(entropies)/len(entropies)).exp()
                assert prof <= mean + Decimal('1e-60')
        t = example()
        mean,var=mean_variance(t,2,precision=70)
        assert abs(mean-Decimal(5)/3) < Decimal('1e-65')
        assert abs(var-Decimal(2)/9) < Decimal('1e-65')
        print('Exact signed-product cases:',exact_cases)
        print('Binomial normalization cases:',normalization_cases)
        print('High-precision moment cases:',nonlinear_cases)
        print('Three-individual example: mean=5/3; variance=2/9; transformed profile=2^(2/3).')
        # Make the nonclock boundary operational, not merely documentary.
        bad = Tree(Fraction(0),0,Tree(Fraction(1),2),Tree(Fraction(2),1))
        try:
            moments(bad,2)
            raise AssertionError('Nonclock input was accepted.')
        except ValueError:
            pass
        # Unary edges must not create a shallow dummy observation tip.
        unary = from_json({'children': [
            {'length': '1/3', 'children': [{'length': '2/3', 'count': 2}]},
            {'length': 1, 'count': 1}]})
        assert moments(unary, 2, precision=70) == moments(t, 2, precision=70)
        star = from_json({'children': [{'length': 1, 'count': 1} for _ in range(3)]})
        assert abs(moments(star, 2, precision=70)['1'] - 2) < Decimal('1e-65')
        print('Unary/multifurcating adapters checked; nonclock input rejected; all checks passed.')


if __name__ == '__main__':
    verify()
