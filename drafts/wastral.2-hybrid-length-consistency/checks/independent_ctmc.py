from functools import lru_cache
from itertools import combinations
import sympy as s

# A state is a partition of the four sampled lineages and the quartet
# topology fixed by its first merger; no expected-weight formula is used.
def canonical(parts,q): return tuple(sorted(parts)),q
start=canonical((1,2,4,8),-1)
qmap={3:0,12:0,5:1,10:1,9:2,6:2}
def transitions(st, pops=(15,)):
 parts,q=st
 ans=[]
 for i,j in combinations(range(len(parts)),2):
  if any(parts[i]&p==parts[i] and parts[j]&p==parts[j] for p in pops):
   merged=parts[i]|parts[j]
   nq=qmap[merged] if q<0 else q
   ans.append(canonical([parts[t] for t in range(len(parts)) if t not in (i,j)]+[merged],nq))
 return ans
states=[start]
for st in states:
 for z in transitions(st):
  if z not in states: states.append(z)
ix={st:i for i,st in enumerate(states)}
def reward(st):
 p=st[0]; single=sum(x.bit_count()==1 for x in p)
 return 2*single if len(p)==2 else single if len(p)>2 else 0
@lru_cache(None)
def root_value(st,lam,target):
 p,q=st
 if len(p)==1:return s.Integer(q==target)
 z=transitions(st)
 return sum(root_value(x,lam,target) for x in z)/(len(z)+lam*reward(st))
def phase(pops,lam,t,after):
 Q=s.zeros(len(states))
 for i,st in enumerate(states):
  z=transitions(st,pops)
  Q[i,i]=-len(z)-lam*reward(st)
  for x in z:Q[i,ix[x]]+=1
 return (Q*t).exp()*after

def balanced(lam,a,b,troot):
 vals=[]
 for target in range(3):
  F=s.Matrix([root_value(st,lam,target) for st in states])
  # Species cherries start at heights a<=b; root at troot.
  F=phase((3,12),lam,troot-b,F)
  F=phase((3,4,8),lam,b-a,F)
  vals.append(s.simplify(s.exp(-4*lam*a)*F[0]))
 return vals

def caterpillar(lam,a,f,h):
 vals=[]
 for target in range(3):
  F=s.Matrix([root_value(st,lam,target) for st in states])
  F=phase((7,8),lam,h,F)
  F=phase((3,4,8),lam,f,F)
  vals.append(s.simplify(s.exp(-4*lam*a)*F[0]))
 return vals

def candidate(lam,L,f):
 k=1+2*lam; g=s.exp(-lam*L);z=s.exp(-k*f)
 B=g*z/(k*(k+2));A=B+g*(1-z)/(k*k)
 return [s.simplify(v) for v in (A,B,B)]

checks=[]
for lam in (0,1,2):
 a=s.log(2)/4;b=a;root=a+s.log(2)/2
 got=balanced(lam,a,b,root);expected=candidate(lam,2*a+2*b,2*root-a-b)
 assert all(s.simplify(x-y)==0 for x,y in zip(got,expected)),('balanced',lam,got,expected)
 checks.append(('balanced',lam,list(map(str,got))))
 a=s.log(2)/4;f=s.log(2);h=s.log(3)
 got=caterpillar(lam,a,f,h);expected=candidate(lam,4*a+2*f+2*h,f)
 assert all(s.simplify(x-y)==0 for x,y in zip(got,expected)),('caterpillar',lam,got,expected)
 checks.append(('caterpillar',lam,list(map(str,got))))
print('PASS: independent literal 25-state MSC reward process, both rooted shapes, lambda=0,1,2')
for x in checks:print(x)
