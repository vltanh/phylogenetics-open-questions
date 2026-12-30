"""Exact height-conditioned moment scan for Yule-Harding trees."""
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb, prod


@cache
def exponents(dimension, order):
    if dimension == 0:
        return ((),)
    return tuple((a,*rest) for a in range(order+1)
                 for rest in exponents(dimension-1,order-a))


class MomentSpace:
    def __init__(self, dimension, order):
        self.d = dimension
        self.degree = order
        self.zero = (0,)*dimension
        self.indices = exponents(dimension,order)
        self.ones = tuple(tuple(int(i == j) for j in range(dimension)) for i in range(dimension))
        self.entries = {a:i for i,a in enumerate(self.indices)}
        self.zero_vector = (F(0),)*len(self.indices)
        self.product_index = []
        for a in self.indices:
            terms = []
            for b in product(*(range(j+1) for j in a)):
                c = tuple(x-y for x,y in zip(a,b))
                terms.append((self.entries[b],self.entries[c],prod(comb(x,y) for x,y in zip(a,b))))
            self.product_index.append(tuple(terms))

    def deterministic(self, values):
        return tuple(prod(x**p for x,p in zip(values,a,strict=True)) for a in self.indices)

    def join(self, left, right):
        """Moment vector of an independent componentwise sum, with weights."""
        return tuple(sum(w*left[i]*right[j] for i,j,w in terms
                         if left[i] and right[j]) for terms in self.product_index)

    def polynomial_product(self, p, q):
        result = {}
        for a,x in p.items():
            for b,y in q.items():
                c=tuple(i+j for i,j in zip(a,b))
                if sum(c)<=self.degree:
                    result[c]=result.get(c,0)+x*y
        return {k:v for k,v in result.items() if v}

    def affine(self, vector, matrix, offset):
        """Apply x ↦ matrix*x+offset to the finite raw moment vector."""
        monomials = []
        for row,c in zip(matrix,offset,strict=True):
            linear = {self.ones[j]:a for j,a in enumerate(row) if a}
            if c:
                linear[self.zero] = c
            powers = [{self.zero:1}]
            for _ in range(self.degree):
                powers.append(self.polynomial_product(powers[-1],linear))
            monomials.append(powers)
        out = []
        for ex in self.indices:
            p={self.zero:1}
            for i,a in enumerate(ex):
                p=self.polynomial_product(p,monomials[i][a])
            out.append(self.moment(vector,p))
        return tuple(out)

    def moment(self, vector, polynomial):
        return sum(a*vector[self.entries[m]] for m,a in polynomial.items())


def scan(n,space,leaf,matrix,toll):
    """Yield each exact-height layer as a list indexed by leaf count."""
    z=space.zero_vector
    cdf=[z,space.deterministic(leaf)]+[z]*(n-1)
    previous=[z]*(n+1)
    yield 0,cdf
    for h in range(1,n):
        current=[z]*(n+1)
        accum=list(cdf)
        exact=[z]*(n+1)
        for size in range(2,min(n,2**h)+1):
            if h>=size:
                current[size]=previous[size]
                continue
            temp=[F(0)]*len(space.indices)
            for i in range(1,size//2+1):
                j=size-i
                if not cdf[i][0] or not cdf[j][0]:
                    continue
                v=space.join(cdf[i],cdf[j])
                weight=F(1 if i==j else 2,size-1)
                for k,x in enumerate(v):
                    temp[k]+=weight*x
            current[size]=tuple(temp)
            delta=tuple(x-y for x,y in zip(temp,previous[size]))
            if delta[0]:
                row=space.affine(delta,matrix,toll(size,h))
                accum[size]=tuple(x+y for x,y in zip(row,cdf[size]))
                exact[size]=row
        yield h,exact
        cdf,previous=accum,current


def balance_statistics(n):
    """Return height law and exact means/covariances of five named indices."""
    if n < 1:
        raise ValueError("at least one leaf is required")
    space=MomentSpace(4,4)
    A,B,S,Z=space.ones
    z=space.zero
    matrix=((1,0,0,0),(0,F(1,2),0,0),(0,0,1,0),(0,0,2,1))
    root=lambda size,h:(F(1,h),1,size,size)
    names=("B1","B2","height","Sackin","depth_variance")
    means=[F(0)]*len(names)
    cross=[[F(0)]*len(names) for _ in names]
    law={}
    for h,table in scan(n,space,(0,0,0,0),matrix,root):
        row=table[n]
        if not row[0]:
            continue
        law[h]=row[0]
        representations=({A:1,z:-F(1,h) if h else 0},{B:1},{z:h},{S:1},
                         {Z:F(1,n),(0,0,2,0):-F(1,n*n)})
        for i,f in enumerate(representations):
            means[i]+=space.moment(row,f)
            for j,g in enumerate(representations[:i+1]):
                cross[i][j]+=space.moment(row,space.polynomial_product(f,g))
    cov=[[cross[max(i,j)][min(i,j)]-x*y for j,y in enumerate(means)] for i,x in enumerate(means)]
    return names,law,means,cov


def basis_coordinates(n,height_features,depth_features):
    """Return joint moments, using the depth counts through the deepest request."""
    heights=tuple(height_features)
    depths=tuple(depth_features)
    cap=max(depths,default=-1)
    d=len(heights)+max(0,cap+1)
    if n<1 or d<1 or any(z<0 for z in depths):
        raise ValueError("need a positive leaf count and defined basis coordinates")
    space=MomentSpace(d,2)
    leaf=[0]*d
    if cap>=0:
        leaf[len(heights)]=1
    active={i:i for i in range(len(heights))}
    active.update({len(heights)+i:len(heights)+i-1 for i in range(1,cap+1)})
    matrix=tuple(tuple(int(active.get(i)==j) for j in range(d)) for i in range(d))

    def root(size,h):
        return tuple(int(x==(size,h)) for x in heights)+(0,)*(d-len(heights))

    selected=tuple(range(len(heights)))+tuple(len(heights)+d0 for d0 in depths)
    moment=[F(0)]*len(space.indices)
    for _,table in scan(n,space,leaf,matrix,root):
        for k,value in enumerate(table[n]):
            moment[k]+=value
    mean=[moment[space.entries[space.ones[i]]] for i in selected]
    second=[[moment[space.entries[tuple(x+y for x,y in zip(space.ones[i],space.ones[j]))]]
             for j in selected] for i in selected]
    cov=[[v-mean[i]*mean[j] for j,v in enumerate(row)] for i,row in enumerate(second)]
    return mean,cov
