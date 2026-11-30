#!/usr/bin/env python3
"""All-variable coefficient identities, independently expanded from subset sizes.
Requires sympy; no Lean compilation is performed.
"""
import json
from math import comb
import sympy as S
r,x=S.symbols('r x')

def binom(a,k):
    return S.prod(a-i for i in range(k))/S.factorial(k)

def convolution(a,b,d):
    return sum(a[i]*b[d-i] for i in range(d+1)) if d>=0 else 0

def merge(a,b):
    c=[[0]*4 for _ in range(5)]
    for size in range(1,5):
        for degree in range(size-1,4):
            for i in range(5-size):
                for j in range(5-size):
                    if 2*size+i+j-2 <= degree:
                        c[size][degree] += binom(r-size,i)*binom(r-size-i,j)*\
                            convolution(a[size+i],b[size+j],degree)
            for i in range(1,size):
                c[size][degree] += comb(size,i)*convolution(a[i],b[size-i],degree-1)
            c[size][degree]=S.expand(c[size][degree])
    return c

def profile(prefix):
    a=[[0]*4 for _ in range(5)]
    for size in range(1,5):
        for degree in range(size-1,4):
            a[size][degree]=S.Symbol(f'{prefix}{size}{degree}')
    a[1][0]=1
    return a

def pendant(a,degree):
    return S.expand(sum(binom(r,size)*(size*a[size][degree]+
        ((r-size)*a[size][degree-1] if degree else 0)) for size in range(1,5)))

def low(n,i,s,h):
    return {'11':2*x*(n-1-i),'21':2*i,
            '12':x*((n-3)*((2*n-5)*x-3)+(5*x+3)*i+(x+3)*s-4*h-6*x-6),
            '22':4*x*(n-1-i-s)+4*h,'32':6*s}

def closed(n,c):
    return x**3*(4*n**3-36*n*n+107*n-105)/3+\
        x*x*(-2*c-6*n*n+37*n-51)+x*(2*c+8*n-34)

def corrected(n,i,s,h,c):
    return closed(n+1,c+2-s)+x*(x*x+5*x+14)*(1-i)+4*x*(i-s+h)

def main():
    a,b=profile('a'),profile('b');parent=merge(a,b)
    n,m,i,j,s,t,h,k,c,d=S.symbols('n m i j s t h k c d')
    substitution={**{S.Symbol('a'+key):val for key,val in low(n,i,s,h).items()},
                  **{S.Symbol('b'+key):val for key,val in low(m,j,t,k).items()}}
    checked=[]
    for key,target in low(n+m,1,i+j,i*j).items():
        actual=parent[int(key[0])][int(key[1])].subs(r,x+1).subs(substitution)
        assert S.expand(actual-target)==0,key
        checked.append('low_'+key)
    difference=S.expand((pendant(parent,3)-pendant(a,3)-pendant(b,3))/r)
    actual=difference.subs(r,x+1).subs(substitution)+\
        corrected(n,i,s,h,c)+corrected(m,j,t,k,d)
    target=corrected(n+m,1,i+j,i*j,c+d+1-i-j+i*j)
    assert S.expand(actual-target)==0,'third invariant'
    checked.append('corrected_third')
    assert S.expand((x+1)*(closed(n,c)-closed(n,d))+2*(x+1)*x*(x-1)*(c-d))==0
    checked.append('equal_size_difference')
    assert S.expand(4*closed(n,c).subs(x,3)-24*(6*n**3-63*n*n+220*n-251-2*c))==0
    checked.append('four_state_specialization')
    print(json.dumps({'status':'passed','identities':checked,
        'method':'symbolic polynomial identities over rational coefficients',
        'tree_or_color_bounds':'none for the invariant identities',
        'lean_compiled':False},indent=2))

if __name__=='__main__':main()
