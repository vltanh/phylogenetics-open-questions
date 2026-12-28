from fractions import Fraction as Q
from itertools import product
from random import Random
from model import fit, analyze, direct_loss, directly_optimize, critical_example

rng=Random(201112)
tests=0
for m in (1,2,3):
  for _ in range(120):
    ks=[rng.randint(2,4) for h in range(m)]
    data=[]
    for _ in range(rng.randint(1,6)):
      w=Q(rng.randint(0,7),rng.randint(1,7))
      xs=tuple((rng.randrange(ks[h]),Q(rng.randint(0,10),rng.randint(1,6))) for h in range(m))
      data.append((w,xs))
    if sum(w for w,_ in data)==0: continue
    fs=analyze(data,ks)
    for s in range(m+1):
      got=fit(data,ks,s)
      assert got['loss']==directly_optimize(data,ks,s),(m,ks,data,s,got)
      assert got['loss']==direct_loss(data,got['centers'],dict(zip(got['active'],got['pairs'])))
      tests+=1

# Critical three-atom distribution, exact probability weights.
critical=critical_example(Q(4,5),Q(1,10),Q(1,10))
assert critical['centers']==((None,Q(0)),)
assert critical['pairs']==((1,2),)
assert critical['loss']==5
for e in (Q(1,100),Q(1,1000)):
  # Shift mass from each discordant ray into the distinguished ray.
  p=critical_example(Q(4,5)+2*e,Q(1,10)-e,Q(1,10)-e)
  q=critical_example(Q(4,5)-2*e,Q(1,10)+e,Q(1,10)+e)
  assert p['centers'][0][0]==0
  assert p['pairs'][0][0]==0
  assert p['loss']==10-100*e
  assert q['centers'][0]==(None,Q(0))
  assert q['pairs']==((1,2),)
  assert q['loss']==5-Q(25,2)*e

# Overlapping diagonal, a sharp caution against unrestricted PCA interpretation.
for m in (3,8):
  data=[(Q(1,2),tuple((0,Q(1)) for h in range(m))),
        (Q(1,2),tuple((1,Q(1)) for h in range(m)))]
  for s in range(m+1):
    assert fit(data,[2]*m,s)['loss']==m-s

print({'exact_bruteforce_rank_cases':tests,'critical_fixture':True,'diagonal_examples':2})
