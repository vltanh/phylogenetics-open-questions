"""Independent uniform-labelled-subset verification, not implementation-shaped tests."""
from solver import *
from itertools import combinations
from math import isclose
from random import Random
from time import perf_counter


def individual_edges(t):
    """Independently flatten descendants into sets of labelled observations."""
    next_label = 0
    edges = []
    def visit(node):
        nonlocal next_label
        if node.children:
            members = set().union(*(visit(c) for c in node.children))
        else:
            members = set(range(next_label, next_label + node.count))
            next_label += node.count
        edges.append((node.length, members))
        return members
    visit(t)
    return next_label, edges


def brute(t, m):
    n, edges = individual_edges(t)
    h = depth(t)
    q1 = []; q2 = []; hist = defaultdict(int)
    it, _ = integer_tree(t)
    _, int_edges = individual_edges(it)
    for sample in combinations(range(n), m):
        s = set(sample)
        entropy = 0
        collision = Fraction()
        for length, members in edges:
            k = len(s & members)
            p = Fraction(k, m)
            collision += length * p * p
            if k:
                entropy -= float(length / h) * float(p) * log(float(p))
        q1.append(exp(entropy))
        q2.append(h / collision)
        hist[sum(int(length)*len(s & members)**2 for length, members in int_edges)] += 1
    a = sum(q1)/len(q1); b = sum(x*x for x in q1)/len(q1)
    c = sum(q2)/len(q2); d = sum(x*x for x in q2)/len(q2)
    return a,b,c,d,dict(sorted(hist.items()))


def random_tree(rng, nleaves, height):
    if nleaves == 1:
        return Node(Fraction(height), rng.randint(1, 2))
    split = rng.randrange(1, nleaves)
    stem = rng.randrange(height + 1)
    return Node(Fraction(stem), children=(random_tree(rng, split, height-stem),
                                         random_tree(rng, nleaves-split, height-stem)))


def main():
    rng = Random(73133)
    cases = 0
    trees = [read_tree(json.load(open(__file__.replace('verify.py','witness.json'))))]
    for n in range(2, 6):
        for _ in range(10):
            trees.append(random_tree(rng, n, 3))
    # Multifurcating, empty-leaf, and rational-length cases are deliberate.
    trees.extend([
        Node(Fraction(0), children=tuple(Node(Fraction(1,3), c) for c in (0,2,1,2))),
        Node(Fraction(1,2), children=(Node(Fraction(1,3),2),Node(Fraction(1,3),1)))])
    for t in trees:
        for m in range(1, t.size + 1):
            a,b,c,d,hist = brute(t,m)
            x,_ = shannon_moment(t,m,1); y,_ = shannon_moment(t,m,2)
            assert isclose(x,a,rel_tol=2e-12,abs_tol=2e-12)
            assert isclose(y,b,rel_tol=2e-12,abs_tol=2e-12)
            result = inverse_simpson_moments(t,m)
            assert result['mean'] == c and result['second_moment'] == d
            got,_,_ = collision_distribution(t,m)
            assert got == hist
            # A third, noninteger moment checks the claimed all-real-r extension.
            z,_ = shannon_moment(t,m,-0.5)
            n, edges = individual_edges(t)
            zs=[]
            for sam in combinations(range(n),m):
                S=set(sam)
                H=sum(-float(l/depth(t))*len(S&A)/m*log(len(S&A)/m)
                      for l,A in edges if len(S&A)>0)
                zs.append(exp(-0.5*H))
            assert isclose(z,sum(zs)/len(zs),rel_tol=2e-12,abs_tol=2e-12)
            cases += 1
    general_cases=0
    def random_nonclock(n):
        if n==1:return Node(Fraction(rng.randint(1,4),rng.randint(1,3)),rng.randint(1,2))
        cut=rng.randrange(1,n)
        return Node(Fraction(rng.randint(0,2),2),children=(random_nonclock(cut),random_nonclock(n-cut)))
    for t in trees+[random_nonclock(n) for n in range(2,6) for _ in range(6)]:
        for m in range(1,t.size+1):
            result=general_inverse_simpson_moments(t,m)
            it,_=integer_tree(t)
            n,edges=individual_edges(it)
            hist,radix,_=general_collision_distribution(t,m)
            brutehist=defaultdict(int); values=[]; shannon=[]
            for sam in combinations(range(n),m):
                S=set(sam)
                mass=sum(int(l)*len(S&A) for l,A in edges)
                collision=sum(int(l)*len(S&A)**2 for l,A in edges)
                brutehist[radix*mass+collision]+=1
                values.append(Fraction(m*mass,collision))
                H=sum(-int(l)*len(S&A)/mass*log(len(S&A)/m)
                      for l,A in edges if len(S&A)>0)
                shannon.append(exp(H))
            first=sum(values)/len(values); second=sum(v*v for v in values)/len(values)
            assert result['mean']==first and result['second_moment']==second
            assert hist==dict(sorted(brutehist.items()))
            for r in (1,2,-0.5):
                got,_=general_shannon_moment(t,m,r)
                expected=sum(x**r for x in shannon)/len(shannon)
                assert isclose(got,expected,rel_tol=3e-12,abs_tol=3e-12)
            general_cases+=1
    print(f'{general_cases} additional nonclock/clock cases passed: exact packed distributions and 3 conditioned q1 moments.')
    witness = inverse_simpson_moments(trees[0],2)
    assert witness['mean']==Fraction(5,3) and witness['variance']==Fraction(2,9)
    assert Fraction(5,3)>1/Fraction(2,3) # Transform-of-mean collision is 3/2.
    print(f'{cases} independent sample-distribution cases passed; 6 comparisons per case.')
    def balanced(k):
        if k==0:return Node(Fraction(1),4)
        return Node(Fraction(1),children=(balanced(k-1),balanced(k-1)))
    big = Node(Fraction(0),children=(balanced(4),balanced(4)))
    start=perf_counter()
    demo=run(big,16)
    demo['elapsed_seconds']=round(perf_counter()-start,6)
    for key in ('mean','variance','second_moment'):
        value = Fraction(demo['q2'][key])
        demo['q2'][key] = {'float': float(value),
                           'numerator_bits': value.numerator.bit_length(),
                           'denominator_bits': value.denominator.bit_length()}
    print(json.dumps(demo,indent=2))
    large = Node(Fraction(0),children=(Node(Fraction(1),600),Node(Fraction(1),600)))
    value, operations = shannon_moment(large,600,1)
    assert 1.99 < value <= 2.0
    assert comb(1200,600).bit_length() > 1024
    print(f'Overflow regression passed: N=1200,m=600,q1 mean={value:.12f}, pair products={operations}.')

if __name__=='__main__': main()
