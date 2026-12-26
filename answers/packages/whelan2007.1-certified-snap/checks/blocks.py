"""Pareto pruning of conditional site likelihood vectors on partial cores."""

from functools import cache
from itertools import product
from math import prod


def maximal(vectors):
    """Keep one representative of each componentwise maximal vector."""
    retained = []
    for candidate in sorted(set(vectors), reverse=True):
        # A later lexicographic vector cannot dominate an earlier one.
        if not any(all(a >= b for a,b in zip(previous,candidate)) for previous in retained):
            retained.append(candidate)
    return tuple(retained)


class Block:
    def __init__(self, sites, pendant, internal):
        self.sites = sites
        self.pendant = pendant
        self.internal = internal

    @staticmethod
    def transform(vector, fidelity):
        num, den = fidelity
        values = []
        for a,b in zip(vector[::2],vector[1::2]):
            values.extend(((den+num)*a+(den-num)*b, (den-num)*a+(den+num)*b))
        return tuple(values)

    @cache
    def arm(self, tree):
        if isinstance(tree,int):
            vector = tuple(int((pattern >> tree) % 2 == x) for pattern,_ in self.sites for x in (0,1))
            return (self.transform(vector,self.pendant),)
        return maximal(self.transform(v,self.internal) for v in self.node(tree))

    @cache
    def node(self, tree):
        menus = tuple(sorted(self.arm(child) for child in tree))
        return self.combine(menus)

    @cache
    def group(self, menus):
        if len(menus) == 1:
            return menus[0]
        return maximal(self.transform(v,self.internal) for v in self.combine(menus))

    def combine(self, menus):
        partitions = set()
        for selected in range((1 << (len(menus)-1))-1):
            left, right = [menus[0]], []
            for i, arm in enumerate(menus[1:]):
                (left if selected & (1 << i) else right).append(arm)
            partitions.add(tuple(sorted((tuple(left),tuple(right)))))
        return maximal(tuple(a*b for a,b in zip(x,y))
                       for left,right in partitions
                       for x,y in product(self.group(left),self.group(right)))

    @cache
    def maximum(self, tree):
        tip, = self.arm(0)
        counts = tuple(count for _,count in self.sites)
        return max(prod((tip[2*i]*v[2*i] + tip[2*i+1]*v[2*i+1]) ** multiplicity
                        for i,multiplicity in enumerate(counts)) for v in self.node(tree))


class Blocks:
    def __init__(self, model, partition):
        if sorted(site for block in partition for site in block) != list(model.sites):
            raise ValueError('Every observed site pattern must occur exactly once.')
        self.blocks = tuple(Block(sites,model.shift,model.interior) for sites in partition)
        self.scale = 1 << ((model.n-2) * sum(n for _,n in model.sites))

    def __call__(self, tree):
        result = prod(block.maximum(tree) for block in self.blocks)
        answer, remainder = divmod(result,self.scale)
        assert remainder == 0
        return answer


def chunk_sites(counts, size):
    """Lexicographic pattern blocks for the reference experiments."""
    sites = tuple(sorted(counts.items()))
    return tuple(sites[i:i+size] for i in range(0,len(sites),size))
