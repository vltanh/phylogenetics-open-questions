#!/usr/bin/env python3
"""Independent finite MSC and algebra checks for the balanced-block obstruction.

Exact rational pure-death transition laws use z=exp(-f), without MSC simulation.
Numerical inequalities are cross-checks of hand proofs, not interval certificates.
No Lean invocation is made.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import comb, prod
from pathlib import Path
import importlib.util
import json
import mpmath as mp

mp.mp.dps=100
counts={}
def count(k,n=1):counts[k]=counts.get(k,0)+n
spec=importlib.util.spec_from_file_location('literal_trees',Path(__file__).with_name('verify.py'))
old=importlib.util.module_from_spec(spec);spec.loader.exec_module(old)


def budget_tree(m):
    if m==1:return []
    assert m%2==0
    return budget_tree(m//2)+budget_tree(m//2)+[comb(m,2)]


def check_budgets():
    for r in range(13):
        m=2**r
        actual=sum(budget_tree(m))
        assert 2*actual==2*m*m-(r+2)*m
        assert actual<m*m
        f=F(1,32*m)
        assert 2*f*actual<=F(m,16)
        count('literal_balanced_population_budgets')


@lru_cache(None)
def transition(i,j,z):
    # Spectral formula for a finite Kingman pure-death chain, with rates C(k,2).
    assert 1<=j<=i
    rates={k:comb(k,2)for k in range(j,i+1)}
    pref=prod(rates[k]for k in range(j+1,i+1))
    return pref*sum((z**rates[k]/prod(rates[l]-rates[k]for l in rates if l!=k)
                    for k in rates),start=F(0))


@lru_cache(None)
def lineage_law(m,z):
    if m==1:return (F(0),F(1))
    child=lineage_law(m//2,z)
    incoming=[F(0)]*(m+1)
    for i,pi in enumerate(child):
        for j,pj in enumerate(child):incoming[i+j]+=pi*pj
    out=[F(0)]*(m+1)
    for i in range(2,m+1):
        row=[transition(i,j,z)for j in range(1,i+1)]
        assert all(v>=0 for v in row) and sum(row)==1
        count('exact_kingman_transition_rows')
        for j,pj in enumerate(row,1):out[j]+=incoming[i]*pj
    assert all(v>=0 for v in out) and sum(out)==1
    return tuple(out)


def check_actual_merger_laws():
    for m in [2,4,8,16]:
        # f=-log(z) <=1/(64m-1)<=1/(32m), so the construction's condition holds.
        z=F(64*m-1,64*m)
        law=lineage_law(m,z)
        mgf=sum((p*2**(m-i)for i,p in enumerate(law)),start=F(0))**2
        budget=sum(budget_tree(m))
        assert mgf<=z**(-2*budget)
        joint={(i,j):pi*pj for i,pi in enumerate(law)for j,pj in enumerate(law)if pi*pj}
        assert sum(joint.values())==1
        bad=sum(p for (i,j),p in joint.items()if 2*m-i-j>=F(m,2))
        # Literal finite Markov inequality, independent of the closed-form bound.
        assert bad*2**(m//2)<=mgf
        good_clade=F(0)
        for (i,j),p in joint.items():
            if min(i,j)>=m//2:
                h=old.clade(i+j,i)
                assert h<=F(32,2**m)
                good_clade+=p*h
                count('exact_survivor_monophyly_bounds')
        assert good_clade<=F(32,2**m)
        count('actual_balanced_merger_mgf_laws')


def check_binomials():
    for a in range(1,33):
        for r in range(a,2*a+1):
            for s in range(a,2*a+1):
                assert comb(r+s,r)>=comb(2*a,a)
                assert 2**(2*a)<=(2*a+1)*comb(2*a,a)
                assert old.clade(r+s,r)<=F(32,2**(2*a))
                count('exact_lineage_count_bounds')


def check_irreversible_clades():
    for size in range(3,8):
        block=(1<<size)-1
        outside=1<<size
        full=block|outside
        for a in range(2,size):
            A=(1<<a)-1
            probability=F(0)
            for _,p,clades in old.trees(block):
                # Stem fully coalesces; the outside taxon joins strictly above it.
                all_clades=clades|{block,outside}
                splits={min(C,full^C)for C in all_clades if 1<C.bit_count()<size}
                if A in clades:
                    probability+=p
                    assert min(A,full^A)in splits
                else:
                    witnesses=[C for C in clades if C&A and C&A!=A and C&~A]
                    assert witnesses
                    for C in witnesses:
                        assert C&A and A&~C and C&~A and full&~(A|C)
                    assert min(A,full^A)not in splits
                    count('literal_irreversible_mixed_clades')
            assert probability==old.clade(size,a)
            count('rooted_not_unrooted_escape_laws')
    old.trees.cache_clear()


def check_waiting_products():
    for q in [16,24,32]:
        z=F(q*q-4,q*q)
        # f=-2q log(z), q=r-1. The rational inequalities imply fq>=7,f(q+1)<=9.
        assert 8>=7
        assert F(8*q*(q+1),q*q-4)<=9
        p=prod((1-z**comb(j,2)for j in range(2,q+2)),start=F(1))
        assert p>=F(1,32)**q
        count('exact_finite_absorption_products')


def check_scalar_regimes():
    for m in [32,64,128,256,1024,8192]:
        mm=mp.mpf(m)
        eps=mp.exp(-mm/4)+32*mp.power(2,-m)+(2*mm-1)*mp.exp(-mm)
        assert 0<eps<=2*mp.exp(-mm/4)<mp.mpf('0.5')
        assert mp.log(6*mm)<=mm/4
        assert 1+mm/2<=2*mp.exp(mm/8)
        for n in [4*m,4*m+1,6*m-1,m*m,m*m*m]:
            M=n//(2*m)
            assert M>=2 and n<=3*m*M
            for delta in [mp.mpf('0.49'),mp.mpf('0.01'),mp.exp(-mm)]:
                R=mp.log(M/(-mp.log1p(-delta)))
                assert mp.log(mp.mpf(n)/delta)<=2*mp.exp(mm/8)*R
                count('numerical_packing_confidence_regimes')
        count('numerical_escape_envelopes')


if __name__=='__main__':
    check_budgets();check_actual_merger_laws();check_binomials()
    check_irreversible_clades();check_waiting_products();check_scalar_regimes()
    result={'status':'passed','checks':counts,'numerical_precision':100,
            'proof_status':'Exact rational cross-checks and noncertified numerical checks; no Lean compilation.'}
    Path(__file__).with_name('joint-scale-verification.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))
