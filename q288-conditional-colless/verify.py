"""Check conditional Colless moments using exact fractions and an independent PDA enumeration."""
from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import prod


@cache
def count(n):
    return prod(range(1, 2*n-2, 2))


def splits(s):
    """Each unordered proper root split once; the least label is in the left child."""
    pivot = s & -s
    a = (s-1) & s
    while a:
        if a & pivot:
            yield a, s ^ a
        a = (a-1) & s


@cache
def local(weights):
    """Mean and variance for one PDA resolution of differently sized child blocks."""
    m = len(weights)
    full = (1 << m)-1
    means = [Fraction(0)]*(full+1)
    block_weight = [sum(w for i,w in enumerate(weights) if s >> i & 1) for s in range(full+1)]
    sizes = [s.bit_count() for s in range(full+1)]
    variance = Fraction(0)
    for s in range(1, full+1):
        if sizes[s] == 1:
            continue
        choices = [(count(sizes[a])*count(sizes[b]),
                    abs(block_weight[a]-block_weight[b])+means[a]+means[b])
                   for a,b in splits(s)]
        ns = count(sizes[s])
        assert sum(freq for freq,_ in choices) == ns
        means[s] = sum(freq*value for freq,value in choices)/ns
        conditional = sum(freq*(value-means[s])**2 for freq,value in choices)/ns
        variance += Fraction(ns*count(m-sizes[s]+1),count(m))*conditional
    constant = m <= 2 or (m == 3 and len(set(weights)) == 1)
    assert (variance == 0) == constant
    if m >= 4:
        a, b, *rest = sorted(weights)
        c = sum(rest)
        gap = abs(a-(b+c))+abs(b-c)-abs(a-b)-abs((a+b)-c)
        assert gap == sum(weights)-b
        assert gap*gap <= 2*(2*m-3)*(2*m-5)*variance
    return means[full], variance


def conditional(n, clades):
    """Condition on a laminar family of leaf bitmasks in the uniform labelled model."""
    full = (1 << n)-1
    h = set(clades) | {full} | {1 << i for i in range(n)}
    if any(s <= 0 or s & ~full for s in h) or any(
            a & b not in (0, a, b) for a,b in combinations(h,2)):
        raise ValueError('The specified nonempty clades must form a hierarchy on the supplied taxa.')
    mean = variance = Fraction(0)
    number = 1
    for s in h:
        if s.bit_count() == 1:
            continue
        proper = [a for a in h if a != s and a & s == a]
        children = [a for a in proper if not any(a!=b and a & b == a for b in proper)]
        m,v = local(tuple(sorted(a.bit_count() for a in children)))
        mean += m
        variance += v
        number *= count(len(children))
    return number, mean, variance


@cache
def observations(s):
    """Direct enumeration of binary topologies, computing their score and internal clades."""
    if s & (s-1) == 0:
        return ((0, ()),)
    trees = []
    for a,b in splits(s):
        for va,ca in observations(a):
            for vb,cb in observations(b):
                trees.append((va+vb+abs(a.bit_count()-b.bit_count()),ca+cb+(s,)))
    return tuple(trees)


def check(n):
    full = (1 << n)-1
    totals = defaultdict(lambda: [0,0,0])
    for score, clades in observations(full):
        proper = clades[:-1]
        for k in range(len(proper)+1):
            for subset in combinations(proper,k):
                acc = totals[tuple(sorted(subset))]
                acc[0] += 1
                acc[1] += score
                acc[2] += score*score
    for h,(num,first,second) in totals.items():
        m = Fraction(first,num)
        assert conditional(n,h) == (num,m,Fraction(second,num)-m*m), (n,h)
    print(f'{n} taxa: {len(observations(full))} binary trees, {len(totals)} compatible clade families.')


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--max-leaves',type=int,choices=range(1,9),default=7)
    args = parser.parse_args()
    for degree in range(3, 7):
        for weights in combinations_with_replacement(range(1, 5), degree):
            local(weights)
    for n in range(1,args.max_leaves+1):
        check(n)
    assert conditional(6,[15]) == (45, Fraction(116,15), Fraction(1574,225))
    print('The six-taxon example has 45 refinements, mean 116/15 and variance 1574/225.')
