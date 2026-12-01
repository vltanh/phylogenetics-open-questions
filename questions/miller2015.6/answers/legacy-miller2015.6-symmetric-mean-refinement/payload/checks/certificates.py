#!/usr/bin/env python3
"""Exact certificates for forbidden clades of regular rooted trees."""
from itertools import product,permutations
import json,argparse

def leaves(shape):
 return list(product(*(range(b) for b in shape)))

def source_clades(shape):
 words=leaves(shape)
 return {frozenset(i for i,w in enumerate(words) if w[:d]==u)
         for d in range(len(shape)+1) for u in product(*(range(b) for b in shape[:d]))}

def compatible(a,b):
 return a<=b or b<=a or not (a&b)

def lcp(a,b):
 return next((i for i,(x,y) in enumerate(zip(a,b)) if x!=y),len(a))

def automorphisms(shape):
 if not shape:return [(0,)]
 b=shape[0];sub=automorphisms(shape[1:]);m=len(sub[0]);out=[]
 for p in permutations(range(b)):
  for es in product(sub,repeat=b):
   out.append(tuple(p[i]*m+es[i][j] for i in range(b) for j in range(m)))
 return out

def translate(a,p):return frozenset(p[i] for i in a)

def verify_automorphism(shape,p):
 words=leaves(shape);n=len(words)
 if len(p)!=n or sorted(p)!=list(range(n)):return False
 return all(lcp(words[i],words[j])==lcp(words[p[i]],words[p[j]])
            for i in range(n) for j in range(n))

def crossing_certificate(shape,clade):
 """Return a literal automorphism and three crossing witnesses, or source status."""
 shape=tuple(shape);words=leaves(shape);n=len(words);a=frozenset(clade)
 if any(b<2 for b in shape):raise ValueError('Each arity must be at least two')
 if not a or any(i<0 or i>=n for i in a):raise ValueError('A nonempty valid clade is required')
 if a in source_clades(shape):return {'source_clade':True}
 first=words[min(a)];d=min(lcp(first,words[i]) for i in a);prefix=first[:d]
 children={words[i][d] for i in a}
 partial=None
 for child in sorted(children):
  fiber=[i for i,w in enumerate(words) if w[:d+1]==prefix+(child,)]
  inside=[i for i in fiber if i in a];outside=[i for i in fiber if i not in a]
  if outside:
   partial=(child,words[inside[0]],words[outside[0]]);break
 if partial:
  child,x,y=partial
  def action(w):
   if w[:d+1]!=prefix+(child,):return w
   out=list(w)
   for k in range(d+1,len(shape)):
    if w[k]==x[k]:out[k]=y[k]
    elif w[k]==y[k]:out[k]=x[k]
   return tuple(out)
 else:
  child=min(children);missing=min(set(range(shape[d]))-children)
  def action(w):
   if w[:d]!=prefix:return w
   out=list(w)
   if w[d]==child:out[d]=missing
   elif w[d]==missing:out[d]=child
   return tuple(out)
 index={w:i for i,w in enumerate(words)};p=tuple(index[action(w)] for w in words);b=translate(a,p)
 assert a&b and a-b and b-a
 return {'source_clade':False,'permutation':list(p),
         'intersection':min(a&b),'input_only':min(a-b),'translate_only':min(b-a)}

def verify_certificate(shape,clade,certificate):
 a=frozenset(clade)
 if certificate.get('source_clade'):return a in source_clades(shape)
 p=certificate['permutation']
 if not verify_automorphism(shape,p):return False
 b=translate(a,p)
 return (certificate['intersection'] in a&b and certificate['input_only'] in a-b
         and certificate['translate_only'] in b-a)

if __name__=='__main__':
 parser=argparse.ArgumentParser();parser.add_argument('--shape',default='2,2,2')
 parser.add_argument('--clade',default='0,2')
 args=parser.parse_args();shape=tuple(map(int,args.shape.split(',')))
 a=list(map(int,args.clade.split(',')));c=crossing_certificate(shape,a)
 assert verify_certificate(shape,a,c)
 print(json.dumps(c,indent=2))
