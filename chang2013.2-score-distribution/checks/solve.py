#!/usr/bin/env python3
"""Exact joint duplication/loss histograms over rooted binary species trees.

Input trees use nested two-element JSON arrays; leaves are species-name strings.
Species trees are generated once, with the least species in the left root side.
Missing gene species are retained in the host tree; gene birth is at its root LCA.
"""
from collections import Counter
from functools import lru_cache
import argparse
import json
import random


def forks(tree, index):
    """Return (taxon-mask, list of child-support pairs), preserving multiplicity."""
    pairs = []

    def visit(node):
        if isinstance(node, str):
            return 1 << index[node]
        if not isinstance(node, list) or len(node) != 2:
            raise ValueError('a tree must be a species string or a pair of subtrees')
        a = visit(node[0])
        b = visit(node[1])
        pairs.append((a, b))
        return a | b

    return visit(tree), pairs


def canonical_splits(mask):
    anchor = mask & -mask
    a = (mask - 1) & mask
    while a:
        b = mask ^ a
        if b and a & anchor:
            yield a, b
        a = (a - 1) & mask


def inside(a, b):
    return a & b == a


class Distribution:
    def __init__(self, species, genes):
        if not species or len(set(species)) != len(species):
            raise ValueError('species must be distinct and nonempty')
        self.species = tuple(species)
        self.index = {x: i for i, x in enumerate(species)}
        self.pairs = []
        for g in genes:
            _, fs = forks(g, self.index)
            self.pairs.extend(fs)
        self.full = (1 << len(species)) - 1

    @lru_cache(None)
    def crossing(self, mask):
        return sum(int(inside(a, mask) and not inside(a | b, mask)) +
                   int(inside(b, mask) and not inside(a | b, mask))
                   for a, b in self.pairs)

    def local(self, a, b):
        c = a | b
        d = s = 0
        for u, v in self.pairs:
            p = u | v
            if inside(p, c) and not inside(p, a) and not inside(p, b):
                spec = ((inside(u, a) and inside(v, b)) or
                        (inside(u, b) and inside(v, a)))
                s += spec
                d += not spec
        loss = self.crossing(a) + self.crossing(b) - 2*s
        assert loss >= 0
        return d, loss

    @lru_cache(None)
    def histogram(self, mask=None):
        if mask is None:
            mask = self.full
        if mask & (mask - 1) == 0:
            return Counter({(sum(inside(u | v, mask) for u, v in self.pairs), 0): 1})
        out = Counter()
        for a, b in canonical_splits(mask):
            d, ell = self.local(a, b)
            for (da, la), ca in self.histogram(a).items():
                for (db, lb), cb in self.histogram(b).items():
                    out[da + db + d, la + lb + ell] += ca * cb
        return out

    def sample(self, score, rng=None, mask=None):
        """Exactly uniform integer-rank sampler conditional on one score pair."""
        if rng is None:
            rng = random.Random()
        if mask is None:
            mask = self.full
        count = self.histogram(mask)[tuple(score)]
        if count == 0:
            raise ValueError('requested score has no species trees')
        rank = rng.randrange(count)
        return self.unrank(tuple(score), rank, mask)

    def unrank(self, score, rank, mask=None):
        if mask is None:
            mask = self.full
        if not 0 <= rank < self.histogram(mask)[score]:
            raise ValueError('rank outside the requested score class')
        if mask & (mask - 1) == 0:
            return self.species[mask.bit_length() - 1]
        for a, b in canonical_splits(mask):
            d, ell = self.local(a, b)
            for (da, la), ca in sorted(self.histogram(a).items()):
                sb = score[0] - d - da, score[1] - ell - la
                cb = self.histogram(b)[sb]
                block = ca * cb
                if rank < block:
                    ra, rb = divmod(rank, cb)
                    return [self.unrank((da, la), ra, a), self.unrank(sb, rb, b)]
                rank -= block
        raise AssertionError('histogram/unranking mismatch')

    def summary(self):
        h = self.histogram()
        count = sum(h.values())
        sd = sum(d*c for (d, ell), c in h.items())
        sl = sum(ell*c for (d, ell), c in h.items())
        sd2 = sum(d*d*c for (d, ell), c in h.items())
        sl2 = sum(ell*ell*c for (d, ell), c in h.items())
        sdl = sum(d*ell*c for (d, ell), c in h.items())
        return {'species_trees': count, 'duplication_sum': sd, 'loss_sum': sl,
                'duplication_square_sum': sd2, 'loss_square_sum': sl2,
                'duplication_loss_product_sum': sdl,
                'histogram': [{'duplications': d, 'losses': ell, 'count': c}
                              for (d, ell), c in sorted(h.items())]}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('input', help='JSON object with species and genes arrays')
    p.add_argument('--sample', nargs=2, type=int, metavar=('D', 'L'))
    p.add_argument('--seed', type=int, default=0)
    args = p.parse_args()
    with open(args.input) as f:
        data = json.load(f)
    dist = Distribution(data['species'], data['genes'])
    out = dist.summary()
    if args.sample:
        out['sample'] = dist.sample(tuple(args.sample), random.Random(args.seed))
    print(json.dumps(out, indent=2))

if __name__ == '__main__':
    main()
