#!/usr/bin/env python3
"""Independent exact finite checks, not a proof of the all-height theorem."""
from certificates import *
from fractions import Fraction
from itertools import combinations
from random import Random
import json

def subsets(n):
 for bits in range(1,1<<n):yield frozenset(i for i in range(n) if bits>>i&1)

def random_hierarchy(a,rng):
 if len(a)<2:return [a]
 order=list(a);rng.shuffle(order);k=rng.randrange(1,len(order))
 return [a]+random_hierarchy(frozenset(order[:k]),rng)+random_hierarchy(frozenset(order[k:]),rng)

def main():
 stats={'shapes':0,'nonempty_subsets':0,'full_orbit_tests':0,'crossing_certificates':0,
        'automorphisms_validated':0,'level_orbits':0,'approximate_tree_checks':0,'tamper_rejections':0}
 for shape in [(),(2,),(3,),(4,),(2,2),(2,3),(3,2),(2,2,2),(2,4),(4,2),(3,3)]:
  words=leaves(shape);n=len(words);src=source_clades(shape);group=automorphisms(shape)
  stats['shapes']+=1
  for p in group:assert verify_automorphism(shape,p)
  stats['automorphisms_validated']+=len(group)
  for a in subsets(n):
   actual=all(compatible(a,translate(a,p)) for p in group)
   assert actual==(a in src),(shape,a)
   stats['full_orbit_tests']+=1;stats['nonempty_subsets']+=1
   cert=crossing_certificate(shape,a)
   assert verify_certificate(shape,a,cert)
   if not cert['source_clade']:
    stats['crossing_certificates']+=1
    bad=dict(cert);bad['permutation']=list(range(n))
    assert not verify_certificate(shape,a,bad);stats['tamper_rejections']+=1
  for d in range(len(shape)+1):
   atdepth={frozenset(i for i,w in enumerate(words) if w[:d]==prefix)
            for prefix in product(*(range(b) for b in shape[:d]))}
   a=next(iter(atdepth));orbit={translate(a,p) for p in group}
   assert orbit==atdepth;stats['level_orbits']+=1
 # Quantitative result: arbitrary compatible trees with unrelated topologies.
 rng=Random(20261129);shape=(2,2,2);n=8;group=automorphisms(shape);src=source_clades(shape)
 allsets=list(subsets(n))
 for k in range(40):
  h=random_hierarchy(frozenset(range(n)),rng)
  lens={a:Fraction(rng.randrange(0,11),rng.randrange(1,8)) for a in h}
  assert all(compatible(a,b) for a,b in combinations(lens,2))
  delta=max(abs(lens.get(translate(a,p),0)-lens.get(a,0)) for a in allsets for p in group)
  assert all(length<=delta for a,length in lens.items() if a not in src)
  stats['approximate_tree_checks']+=1
 # Boundary: a cherry swap need not exclude a foreign clade on a caterpillar.
 cat={frozenset([0,1]),frozenset([0,1,2]),frozenset(range(4))}
 foreign=frozenset([2,3]);assert foreign not in cat and translate(foreign,(1,0,2,3))==foreign
 stats['nonhomogeneous_boundary_checks']=1
 print(json.dumps(stats,indent=2))
 return stats

if __name__=='__main__':main()
