"""Independent likelihood check for BAli-Phy initial, right-padded alignments."""
from functools import lru_cache
from itertools import product, zip_longest
from math import fsum, log, prod
from pathlib import Path
import csv

import simulate as sim


@lru_cache(None)
def law(s, fav, t):
    return {a:dict(zip(sim.AA,sim.distribution(a,fav,s,t))) for a in [None,*sim.AA]}


@lru_cache(None)
def col(regime,x):
    def one(s,fav,times):
        kernel = law(s,fav,sim.INNER)
        def fork(a, i):
            return prod(law(s,fav,times[j])[a][x[j]] for j in (i,i+1) if x[j] != '-')
        left = {a:kernel[None][a]*fork(a,0) for a in sim.AA}
        right = {b:fork(b,2) for b in sim.AA}
        return fsum(left[a]*kernel[a][b]*right[b] for a in sim.AA for b in sim.AA)
    if regime == 'matched':
        return fsum(one(4,fav,[sim.PENDANT]*4) for fav in sim.AA)/20
    if regime == 'neutral':
        return one(0,'A',[sim.PENDANT]*4)
    assert regime in ('fitplus','fitminus')
    vals = []
    for z in product((-1,1),repeat=3):
        signs = list(z)+[(1 if regime=='fitplus' else -1)*prod(z)]
        vals.append(one(0,'A',[-0.95*log(.55+.42*i) for i in signs]))
    return fsum(vals)/8


def canonical(x):
    # Every component family after uniform mixing is invariant to letter permutations.
    order = {}
    return tuple('-' if c == '-' else order.setdefault(c,sim.AA[len(order)]) for c in x)


def initial(text, regime):
    inputs = text.strip().splitlines()[1::2]
    assert len(inputs)==4 and not any('-' in row for row in inputs)
    return fsum(log(col(regime,canonical(x))) for x in zip_longest(*inputs,fillvalue='-'))


def observed(d):
    with (d/'run-1/C1.log').open() as f:
        row = next(csv.DictReader(f,delimiter='\t'))
        assert row['iter']=='0'
        return float(row['P1/likelihood'])
