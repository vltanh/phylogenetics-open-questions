from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import comb

def canon(t):
 if isinstance(t,int):return ('l',t)
 return ('n',min(t),max(t))
def join(a,b):return ('n',*sorted((a,b)))
@lru_cache(None)
def mask(t):return (1<<t[1]) if t[0]=='l' else mask(t[1])|mask(t[2])
@lru_cache(None)
def balanced(t):
 full=mask(t);cs=set()
 def visit(u):
  if u[0]=='l':return
  for v in u[1:]:
   s=mask(v)
   if s.bit_count()==2:cs.add(s)
   if (full^s).bit_count()==2:cs.add(full^s)
   visit(v)
 visit(t)
 return len(cs)==3

def mergers(f):
 for i,j in combinations(range(len(f)),2):
  yield tuple(sorted([x for k,x in enumerate(f) if k not in (i,j)]+[join(f[i],f[j])]))
@lru_cache(None)
def final(f):
 if len(f)==1:return F(balanced(f[0]))
 return sum((final(g) for g in mergers(f)),F())/comb(len(f),2)
@lru_cache(None)
def poly(a,b):
 rate=comb(len(a),2)+comb(len(b),2)
 if rate==0:return {0:final(tuple(sorted(a+b)))}
 d={rate:final(tuple(sorted(a+b)))}
 for na,nb in [(g,b) for g in mergers(a)]+[(a,g) for g in mergers(b)]:
  for r,v in poly(na,nb).items():
   c=v/F(rate-r)
   d[r]=d.get(r,F())+c
   d[rate]=d.get(rate,F())-c
 return {k:v for k,v in d.items() if v}
if __name__=='__main__':
 total={}
 for k in range(7):
  a=tuple(('l',i) for i in range(k));b=tuple(('l',i) for i in range(k,6))
  p=poly(a,b);print(k,{r:str(c) for r,c in sorted(p.items())})
  for r,c in p.items():total[r]=total.get(r,F())+F(comb(6,k),64)*c
 print('TOTAL',{r:str(c) for r,c in sorted(total.items()) if c})
 import sympy as s
 x=s.Symbol('x');e=sum(s.Rational(c.numerator,c.denominator)*x**r for r,c in total.items())
 print('B(x)=',s.factor(e));print('star-minus B=',s.factor(s.Rational(1,5)-e))
 print('B(1/2)=',e.subs(x,s.Rational(1,2)))
 print(final.cache_info(),poly.cache_info())
