#!/usr/bin/env python3
"""Exact weighted q-MAXRTC approximation in Q(sqrt(5)); standard library only."""
from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import argparse
import json

@dataclass(frozen=True)
class Quad:
    a: F = F(0)
    b: F = F(0)
    def __post_init__(self):
        object.__setattr__(self, 'a', F(self.a))
        object.__setattr__(self, 'b', F(self.b))
    @staticmethod
    def coerce(x): return x if isinstance(x, Quad) else Quad(x)
    def __add__(self, y):
        y = self.coerce(y); return Quad(self.a+y.a,self.b+y.b)
    __radd__ = __add__
    def __neg__(self): return Quad(-self.a,-self.b)
    def __sub__(self,y): return self+-self.coerce(y)
    def __rsub__(self,y): return self.coerce(y)+-self
    def __mul__(self,y):
        y=self.coerce(y); return Quad(self.a*y.a+5*self.b*y.b,self.a*y.b+self.b*y.a)
    __rmul__=__mul__
    def inv(self):
        d=self.a*self.a-5*self.b*self.b
        if not d: raise ZeroDivisionError
        return Quad(self.a/d,-self.b/d)
    def __truediv__(self,y): return self*self.coerce(y).inv()
    def __rtruediv__(self,y): return self.coerce(y)*self.inv()
    def __pow__(self,n):
        if n<0:return self.inv()**(-n)
        ans=Quad(1)
        while n:
            if n&1:ans=ans*self
            self=self*self;n//=2
        return ans
    def sign(self):
        a,b=self.a,self.b
        if not b:return (a>0)-(a<0)
        if not a:return (b>0)-(b<0)
        if (a>0)==(b>0):return 1 if a>0 else -1
        delta=a*a-5*b*b
        return ((delta>0)-(delta<0))*(1 if a>0 else -1)
    def __lt__(self,y):return (self-self.coerce(y)).sign()<0
    def __le__(self,y):return (self-self.coerce(y)).sign()<=0
    def __float__(self):return float(self.a)+float(self.b)*5**.5
    def json(self):return {'a':str(self.a),'b':str(self.b),'decimal':float(self)}

def base(a,b,c):
    return (a==b and a!=c) or (a!=b and c<a and c<b)

class Template:
    def __init__(self,q):
        if q<2:raise ValueError('q must be at least 2')
        self.q=q
        if q%2:
            self.k=(q+1)//2;self.macro=list(range(self.k))
            self.p=[Quad(F(1,self.k))]*self.k
            self.special=None
        else:
            self.k=q//2;h=self.k-1
            root5=Quad(0,1);d=h*root5+3
            self.macro=list(range(h))+[h,h]
            self.p=[root5/d]*h+[1/d,2/d]
            self.special=(h,h+1)
        self.s=len(self.p)
        self.ratio=Quad(F(1,3))*(1-sum(
            (sum((self.p[i] for i in range(self.s) if self.macro[i]==j),Quad())**3
             for j in range(self.k)),Quad()))
        if self.special is not None:
            a,b=self.special;self.ratio+=self.p[a]*self.p[b]**2
        self.conditional=self._table()
    def supports(self,a,b,c):
        if base(self.macro[a],self.macro[b],self.macro[c]):return True
        return self.special is not None and (a,b,c)==(
            self.special[1],self.special[1],self.special[0])
    def _table(self):
        table={}
        for key in product(range(-1,self.s),repeat=3):
            if -1 not in key:table[key]=Quad(int(self.supports(*key)))
        for free in range(1,4):
            for key in product(range(-1,self.s),repeat=3):
                if key.count(-1)!=free:continue
                at=key.index(-1)
                table[key]=sum((self.p[i]*table[key[:at]+(i,)+key[at+1:]]
                                for i in range(self.s)),Quad())
        assert table[(-1,-1,-1)]==self.ratio
        return table
    def literal_tree(self,assignment):
        groups=[[] for _ in self.p]
        for taxon,slot in assignment.items():groups[slot].append(str(taxon))
        def node(children):
            children=[c for c in children if c is not None]
            if not children:return None
            if len(children)==1:return children[0]
            return tuple(children)
        buckets=[node(g) for g in groups]
        if self.special is not None:
            a,b=self.special
            buckets=buckets[:a]+[node(groups[a]+[buckets[b]])]
        t=buckets[-1]
        for bucket in reversed(buckets[:-1]):t=node([bucket,t])
        def count(t):return 0 if isinstance(t,str) else 1+sum(map(count,t))
        def refine(t):
            if isinstance(t,str):return t,False
            if len(t)>2:return ((t[0],t[1]),)+t[2:],True
            children=list(t)
            for i,child in enumerate(children):
                children[i],changed=refine(child)
                if changed:return tuple(children),True
            return t,False
        while count(t)<self.q:
            t,changed=refine(t)
            assert changed, 'q exceeds n-1'
        assert count(t)==self.q
        return t

def solve(taxa,triplets,q):
    taxa=list(map(str,taxa))
    if len(set(taxa))!=len(taxa):raise ValueError('distinct taxa required')
    if not 2<=q<len(taxa):raise ValueError('require 2 <= q <= n-1')
    taxset=set(taxa); rows=[]
    incident={x:[] for x in taxa}
    for a,b,c,w in triplets:
        a,b,c=str(a),str(b),str(c);w=F(w)
        if len({a,b,c})!=3 or not {a,b,c}<=taxset:raise ValueError('invalid triplet')
        if w<0:raise ValueError('nonnegative weights required')
        rows.append((a,b,c,w))
        for x in (a,b,c):incident[x].append(len(rows)-1)
    template=Template(q);assignment={x:-1 for x in taxa}
    potential=template.ratio*sum((w for *_,w in rows),F())
    trace=[]
    for x in taxa:
        values=[potential]*template.s
        for idx in incident[x]:
            a,b,c,w=rows[idx];key=(assignment[a],assignment[b],assignment[c])
            old=template.conditional[key];at=(a,b,c).index(x)
            for i in range(template.s):
                fresh=key[:at]+(i,)+key[at+1:]
                values[i]+=w*(template.conditional[fresh]-old)
        best=max(range(template.s),key=lambda i:values[i])
        assert potential<=values[best]
        assignment[x]=best;potential=values[best];trace.append(potential)
    score=sum((w for a,b,c,w in rows if template.supports(
        assignment[a],assignment[b],assignment[c])),F())
    assert potential==Quad(score)
    tree=template.literal_tree(assignment)
    return tree,score,template,assignment,trace

def newick(tree):
    if isinstance(tree,str):return "'"+tree.replace("'","''")+"'"
    return '('+','.join(map(newick,tree))+')'

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input',help='JSON with taxa, q, and [x,y,z,weight] triplets')
    args=parser.parse_args()
    with open(args.input) as f:data=json.load(f)
    tree,score,t,assignment,_=solve(data['taxa'],data['triplets'],data['q'])
    print(json.dumps({'newick':newick(tree)+';','certified_assignment_score':str(score),
                      'absolute_ratio':t.ratio.json(),'assignment':assignment},indent=2))
if __name__=='__main__':main()
