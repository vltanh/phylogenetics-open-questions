"""Count labelled binary networks consistent with a positive rooted triplet set.

Cells are (a,b,c), with c the outgroup and a,b the unordered cherry.
Use mode='reduced' to require at least three exits at each gall, 'binary' to
allow triangular galls, or 'tree' for no reticulations.
"""
from functools import cache


def subsets(bits):
    q = bits
    while q:
        yield q
        q = (q-1) & bits


def count(taxa, triplets, mode="binary"):
    if mode not in {"reduced","binary","tree"}:
        raise ValueError("unknown network convention")
    taxa = sorted(set(taxa))
    if not taxa:
        raise ValueError("expected at least one taxon")
    bit = {x: 1 << i for i,x in enumerate(taxa)}
    rows = set()
    for a,b,c in triplets:
        if len({a,b,c}) != 3 or not {a,b,c} <= bit.keys():
            raise ValueError("each triplet needs three distinct input taxa")
        rows.add((bit[a] | bit[b] | bit[c],bit[c]))

    @cache
    def one(bottom, group):
        # A single entire side block; every cell with two of its leaves and a
        # bottom leaf has to put that bottom leaf outside.
        return all(out & bottom for t,out in rows if t & (bottom|group) == t
                   and (t & group).bit_count() == 2)

    def prefix_ok(bottom, group, tail):
        visible = group | tail
        for t,out in rows:
            if t & visible == t:
                g = t & group
                if g and g != t:
                    # Two in the first group require the lone outside leaf.
                    # One in the first group is itself the outgroup.
                    if not out & (g if g.bit_count() == 1 else tail):
                        return False
            elif t & (visible|bottom) == t and (t & bottom).bit_count() == 1:
                top, later = t & group, t & tail
                if top and (not later and not out & bottom or later and out & later):
                    return False
        return True

    @cache
    def side(bottom, visible):
        if not visible:
            return 1
        return sum(network(group)*side(bottom,visible ^ group)
                   for group in subsets(visible)
                   if prefix_ok(bottom,group,visible ^ group))

    def compatible_partition(s,b,l,r):
        for t,out in rows:
            if t & s != t:
                continue
            nb,nl,nr = (t & b).bit_count(),(t & l).bit_count(),(t & r).bit_count()
            if nb == 2 and not out & (l|r):
                return False
            if nb == 0 and nl and nr and not out & (l if nl == 1 else r):
                return False
            if nb == nl == nr == 1 and out & b:
                return False
        return True

    @cache
    def network(s):
        if s.bit_count() == 1:
            return 1
        split = 0
        for left in subsets(s):
            right = s ^ left
            if not right or not left & (s & -s):
                continue
            if compatible_partition(s,0,left,right):
                split += network(left)*network(right)
        if mode == "tree":
            return split
        total = split*(3 if mode == "binary" else 1)
        for bottom in subsets(s):
            other = s ^ bottom
            if not other:
                continue
            for left in subsets(other):
                right = other ^ left
                if not left & (other & -other) or not compatible_partition(s,bottom,left,right):
                    continue
                sequences = side(bottom,left)*side(bottom,right)
                if not right and one(bottom,left):
                    sequences -= network(left)
                total += network(bottom)*sequences
        return total

    return network((1 << len(taxa))-1)
