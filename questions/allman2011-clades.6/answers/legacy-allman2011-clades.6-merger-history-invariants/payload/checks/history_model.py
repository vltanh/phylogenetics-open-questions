from itertools import combinations,product
from functools import lru_cache
from fractions import Fraction
from collections import Counter

@lru_cache(None)
def merges(forest,r):
 if r==0: return (forest,)
 out=[]
 for i,j in combinations(range(len(forest)),2):
  f=tuple(forest[k] for k in range(len(forest)) if k not in (i,j))+((forest[i],forest[j]),)
  out.extend(merges(f,r-1))
 return tuple(out)

def run(st,counts):
 if isinstance(st,str): return ((st,),)
 a,b,edge=st
 fs=tuple(fa+fb for fa in run(a,counts) for fb in run(b,counts))
 out=[]
 for f in fs:
  out.extend(merges(f,len(f)-1 if edge=='root' else counts[edge]))
 return tuple(out)

def clades(t):
 if isinstance(t,str):return frozenset(),t
 ca,aa=clades(t[0]);cb,bb=clades(t[1]);u=''.join(sorted(aa+bb));return ca|cb|{u},u

def coeff(s):
 import re
 return {clade:int(n) for n,clade in re.findall(r'(-?\d+)\*([A-Z]+)',s)}

shapes={
'quartet_balanced':(('A','B','x'),('C','D','y'),'root'),
'quartet_cat':((('A','B','x'),'C','y'),'D','root'),
'quintet_balanced':((('A','B','x'),'C','y'),('D','E','z'),'root'),
'quintet_pseudo':((('A','B','x'),('D','E','y'),'z'),'C','root'),
'quintet_cat':(((('A','B','x'),'C','y'),'D','z'),'E','root')}
invariants={
'quartet_balanced':['1*AB -1*CD -2*ABC +2*ACD'],
'quartet_cat':['1*AB +2*AC +9*CD -1*ABC -11*ABD -4*ACD'],
'quintet_balanced':['22*CD +5*DE -5*ABC -22*ABD +15*CDE +10*ABCD -25*ABDE -20*ACDE', '11*AB +22*AC -25*DE +14*ABC -22*ABD -44*ACD +24*CDE -50*ABCD +4*ABDE +56*ACDE'],
'quintet_pseudo':['1*AB -1*DE -6*ABC -2*ABD +2*ADE +6*CDE'],
'quintet_cat':['5*AB +10*AC +24*CD +62*DE +2*ABC -20*ABD -29*ABE +8*ACD -58*ACE +45*CDE -7*ABCD -76*ABCE -44*ABDE +2*ACDE']}
if __name__=='__main__':
 for name,st in shapes.items():
  invs=list(map(coeff,invariants[name]));valid=[]
  for t in product(range(4),repeat=3):
   d=dict(zip('xyz',t)); fs=run(st,d)
   if not fs:continue
   assert all(len(f)==1 for f in fs)
   scores=[]
   for inv in invs:
    score=sum(sum(inv.get(c,0) for c in clades(f[0])[0]) for f in fs)
    scores.append(Fraction(score,len(fs)))
   if any(scores):print('NONZERO',name,d,len(fs),scores)
   valid.append((t,len(fs),scores))
  print(name,'valid',len(valid),'histories',sum(x[1] for x in valid),'results',[(x[0],x[1]) for x in valid])
