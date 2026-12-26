"""Exhaustive topology, site-pattern, binomial and rational-certificate checks."""
from fractions import Fraction as F
from itertools import combinations,product
from random import Random
from math import comb
from confidence import *
from bands import band,check_witness,circuit,incompatibility,rows,splits,tail


def all_trees(taxa):
    if len(taxa)==1: return [taxa[0]]
    result=[]
    for size in range(1,len(taxa)):
        for left_rest in combinations(taxa[1:],size-1):
            left=(taxa[0],)+left_rest
            right=tuple(v for v in taxa if v not in left)
            for a in all_trees(left):
                for b in all_trees(right): result.append(fork(a,b))
    return result


def trees_test():
    for n,count in [(4,3),(5,15),(6,105),(7,945)]:
        trees=all_trees(tuple(range(1,n)))
        assert len(trees)==len(set(trees))==count
        triples=list(combinations(range(1,n),3))
        # Represent a property by the indices of every tree that displays it.
        matching={}
        for x,y,c in triples:
            for q in [(x,y,c,0),(x,c,y,0),(y,c,x,0)]:
                matching[frozenset(q[:2]),q[2]]=set(i for i,t in enumerate(trees) if displays(t,q))
        for i,t in enumerate(trees):
            tests=witnesses(t)
            assert len(tests)==n-3
            sets=[matching[frozenset(q[:2]),q[2]] for q in tests]
            assert set.intersection(*sets)=={i}
            for j in range(len(sets)):
                assert len(set(range(count)).intersection(*(sets[:j]+sets[j+1:])))>1
        print(count,'labelled trees on',n,'taxa: every certificate unique and inclusion-minimal')


def law(p):
    # True quartet ab|cd. Root at first fork; edges lead to a,b,c,d and the other fork.
    probs={}
    for flips in product((0,1),repeat=5):
        a,b,c,d,i=flips
        row=((-1)**a,(-1)**b,(-1)**(c+i),(-1)**(d+i))
        weight=F(1)
        for f,prob in zip(flips,p): weight*=prob if f else 1-prob
        probs[row]=probs.get(row,0)+weight
    return probs


def local_test():
    patterns=0
    for p in product([F(0),F(1,4),F(1,2)],repeat=5):
        distribution=law(p)
        wrong=sum(w for (a,b,c,d),w in distribution.items() if a==c and b==d and a!=b)
        assert wrong<=F(1,4)
        corr={(i,j):sum(w*x[i]*x[j] for x,w in distribution.items()) for i,j in combinations(range(4),2)}
        target=corr[0,1]*corr[2,3]
        alt1=corr[0,2]*corr[1,3]
        alt2=corr[0,3]*corr[1,2]
        prod_=F(1)
        for pe in p[:4]: prod_*=1-2*pe
        assert target-alt1==target-alt2==prod_*(1-(1-2*p[4])**2)
        patterns+=1
    # Enumerate the pair law explicitly once, independently of the factor calculation.
    dist=law([F(1,9),F(1,11),F(1,12),F(1,8),F(1,5)])
    pos=neg=0
    for (x,px),(y,py) in product(dist.items(),repeat=2):
        value=x[0]*x[1]*y[2]*y[3]-x[0]*x[2]*y[1]*y[3]
        if value>0: pos+=px*py
        if value<0: neg+=px*py
    assert pos>neg
    for n in range(11):
        for p in [F(0),F(1,8),F(1,2)]:
            mass=F(0)
            for j in range(n+1):
                d=F(comb(n,j))*p**j*(1-p)**(n-j)
                if binomial_tail(n,j,2)<=F(1,10): mass+=d
            assert mass<=F(1,10)
    print(patterns,'quartet edge grids, explicit site pairs and exact conditional sign tests passed.')


def path_test():
    true=fork(fork(1,2),fork(3,4))
    wrong=fork(fork(1,3),fork(2,4))
    bands={}
    for i,j in combinations(range(5),2):
        value=F(1)
        for cut in splits(true):
            if (i in cut)!=(j in cut): value*=F(2,3) if len(cut)>1 else F(3,4)
        bands[i,j]=(value,value)
    # On the incorrect topology a path-sum equality yields four rows that contradict.
    constraints=rows(wrong,bands)
    for q in combinations(range(2*len(bands)),4):
        w={i:1 for i in q}
        if check_witness(constraints,w): break
    else: raise AssertionError('required quartet circuit missing')
    assert circuit([constraints[i][0] for i in w])==[1,1,1,1]
    assert not check_witness(rows(true,bands),w)
    for n in [3,7,11]:
        for p in [F(1,19),F(1,4),F(7,20)]:
            err=F(0)
            for x in range(n+1):
                lo,hi=band(n,x,F(1,10),10)
                if not lo<=1-2*p<=hi: err+=F(comb(n,x))*p**x*(1-p)**(n-x)
            assert err<=F(1,10)
    # Omitting lower fidelity constraints at zero and recording a zero upper endpoint.
    b=dict(bands); b[0,1]=(F(0),F(0))
    cert=incompatibility(wrong,b)
    assert cert is not None and check_witness(rows(wrong,b),cert)
    print('Exact five-taxon path contradiction, rational bands and zero endpoints passed.')


def demo():
    gen=Random(1978)
    T=fork(fork(1,2),fork(3,4))
    def draw():
        out=[gen.choice([-1,1])]+[0]*4
        def make(t,parent):
            value=parent*(-1 if gen.random()<(0.18 if isinstance(t,tuple) else .015) else 1)
            if isinstance(t,int): out[t]=value
            else:
                make(t[0],value);make(t[1],value)
        root=out[0]*(-1 if gen.random()<.015 else 1)
        make(T[0],root);make(T[1],root)
        return out
    train=[draw() for _ in range(200)]
    held=[draw() for _ in range(900)]
    tree,p=infer(train,held)
    assert tree==T and p<F(1,20)
    print('Independent 200/900-site example:',tree,'paired p-value',format(float(p),'.5g'))


if __name__=='__main__':
    trees_test()
    local_test()
    path_test()
    demo()
