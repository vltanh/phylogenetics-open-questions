"""Exact fixed-size sampling of rooted binary, leaf-labelled level-1 networks.

--stratum R B conditions jointly on number of reticulations and number of
reticulate two-leaf restrictions. Without --stratum use uniform sampling.
Each split samples its complete integer mass by rejection from fair bits.
"""
from collections import Counter
from math import comb
from random import Random
import argparse
import json
import secrets


class Sampler:
    def __init__(self, n, *, refined=True):
        if type(n) is not int or n < 1:
            raise ValueError('n must be a positive integer')
        self.n = n
        self.refined = refined
        self.counts = {}
        for size in range(n + 1):
            for kind in ('N', 'S', 'Q'):
                mass = Counter()
                if (kind == 'N' and size == 1) or (kind in ('S','Q') and size == 0):
                    mass[(0,0)] = 1
                else:
                    for tag, left, right, a, shift in self.splits(kind, size):
                        c = comb(size, a)
                        for (r1,b1), x in self.counts[left,a].items():
                            for (r2,b2), y in self.counts[right,size-a].items():
                                key = (r1+r2+shift[0], b1+b2+shift[1])
                                mass[key] += c*x*y
                    if kind == 'N':
                        assert all(v % 2 == 0 for v in mass.values())
                        mass = Counter({key:v//2 for key,v in mass.items()})
                self.counts[kind,size] = mass

    def splits(self, kind, n):
        if kind == 'N':
            for a in range(1,n):
                yield 'fork','N','N',a,(0,0)
                yield 'gall','N','Q',a,(1,a*(n-a)) if self.refined else (0,0)
        elif kind == 'S':
            for a in range(1,n+1):
                yield 'cons','N','S',a,(0,0)
        else:
            for a in range(n+1):
                yield 'pair','S','S',a,(0,0)

    def _draw(self, kind, labels, key, rng):
        n = len(labels)
        if kind == 'N' and n == 1:
            return labels[0]
        if n == 0:
            return ([],[]) if kind == 'Q' else []
        z = self.counts[kind,n][key]
        ticket = rng.randrange(2*z if kind == 'N' else z)
        for tag, left, right, a, (dr,db) in self.splits(kind,n):
            for (r1,b1), x in self.counts[left,a].items():
                other = (key[0]-dr-r1,key[1]-db-b1)
                y = self.counts[right,n-a][other]
                weight = comb(n,a)*x*y
                if ticket >= weight:
                    ticket -= weight
                    continue
                order = rng.sample(labels,n)
                v = self._draw(left,order[:a],(r1,b1),rng)
                w = self._draw(right,order[a:],other,rng)
                if tag == 'fork': return ('fork',v,w)
                if tag == 'gall': return ('gall',v,*w)
                if tag == 'cons': return [v]+w
                return (v,w)
        raise AssertionError('inconsistent coefficient table')

    def sample(self, *, stratum=None, masses=None, rng=None):
        """With masses={(r,b): positive integer}, choose strata in that ratio.

        Each supplied mass is for the entire stratum. Multiply by its count
        first if the desired input is a per-network weight.
        """
        if rng is None:
            rng = secrets.SystemRandom()
        counts = self.counts['N',self.n]
        if stratum is not None and masses is not None:
            raise ValueError('choose either a stratum or a mixture')
        if (stratum is not None or masses is not None) and not self.refined:
            raise ValueError('stratified draws require a refined table')
        if stratum is not None:
            key = tuple(stratum)
            if not counts.get(key):
                raise ValueError('empty stratum')
        else:
            weights = counts if masses is None else masses
            if not weights or any(not counts.get(key) or type(v) is not int or v <= 0 for key,v in weights.items()):
                raise ValueError('weights must be positive integers on nonempty strata')
            ticket = rng.randrange(sum(weights.values()))
            for key,weight in weights.items():
                if ticket < weight: break
                ticket -= weight
        return self._draw('N',list(range(self.n)),key,rng)


def graph(code):
    """Expand an ordered presentation to an arc list with fixed taxon labels."""
    arcs, leaves = [], {}
    next_vertex = 0
    def node(*children):
        nonlocal next_vertex
        u = next_vertex
        next_vertex += 1
        arcs.extend((u,v) for v in children)
        return u
    def build(t):
        if isinstance(t,int):
            u = node()
            leaves[u] = t
            return u
        if t[0] == 'fork':
            return node(build(t[1]),build(t[2]))
        bottom = node(build(t[1]))
        ends = []
        for side in t[2:]:
            v = bottom
            for exit_tree in reversed(side):
                v = node(build(exit_tree),v)
            ends.append(v)
        return node(*ends)
    root = build(code)
    return dict(root=root,leaves=leaves,arcs=arcs)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n', type=int)
    parser.add_argument('--stratum',nargs=2,type=int,metavar=('R','B'))
    parser.add_argument('--seed',type=int)
    a = parser.parse_args()
    sampler = Sampler(a.n,refined=a.stratum is not None)
    draw = sampler.sample(stratum=a.stratum,rng=Random(a.seed) if a.seed is not None else None)
    print(json.dumps(graph(draw)))
