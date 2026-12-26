"""Exact count for reduced level-at-most-k networks with signed triplet constraints.

Generators and switches are enumerated explicitly. The method is intended for
small data. Its worst-case dependence on n is singly exponential for fixed k.
"""
from functools import cache
from itertools import product

from count import subsets
from generators import generators


def count_reduced(taxa, k, required=(), forbidden=()):
    names = sorted(set(taxa))
    if not names or k < 0:
        raise ValueError("expected a nonempty taxon set and a nonnegative level")
    bit = {x:1 << i for i,x in enumerate(names)}
    rules = []
    for collection,present in ((required,True),(forbidden,False)):
        for a,b,c in set(map(tuple, collection)):
            if len({a,b,c}) != 3 or not {a,b,c} <= bit.keys():
                raise ValueError("invalid triplet")
            bits = (bit[a],bit[b],bit[c])
            rules.append((sum(bits),bits,present))
    gens = [g for r in range(1,k+1) for g in generators(r)]

    def combine(first,second):
        result = [0]*4
        for i,a in enumerate(first):
            for j,b in enumerate(second):
                result[min(i+j,3)] += a*b
        return result

    @cache
    def network(s):
        if s.bit_count() == 1:
            return 1
        rows = [(bits,obs) for t,bits,obs in rules if t&s == t]
        result = 0
        for left in subsets(s):
            right = s^left
            if not right or not left & (s & -s):
                continue
            for bits,obs in rows:
                membership = [bool(v & left) for v in bits]
                if len(set(membership)) == 2 and (membership.count(membership[2]) == 1) != obs:
                    break
            else:
                result += network(left)*network(right)

        leaves = sorted(1 << i for i in range(len(names)) if s & (1 << i))
        for g in gens:
            n_arcs = len(g.arcs)
            for assignment in product(range(g.ports),repeat=len(leaves)):
                used = set(assignment)
                if len(used)<2 or any(t not in used for t in range(n_arcs,g.ports)):
                    continue
                if any(sum(t not in used for t in pair)>1 for pair in g.parallel):
                    continue
                if any(tuple(action[t] for t in assignment)<assignment for action in g.actions):
                    continue
                side_of = dict(zip(leaves,assignment))
                groups = [sum(v for v in leaves if side_of[v]==t) for t in range(g.ports)]
                local = [[] for _ in groups]
                for bits,obs in rows:
                    sides = tuple(side_of[v] for v in bits)
                    if len(set(sides)) == 3:
                        if (2 in g.outgroups(tuple((t,0) for t in sides))) != obs:
                            break
                    else:
                        owner = next(t for t in sides if sides.count(t) >= 2)
                        local[owner].append((bits,obs,sides))
                else:
                    ways = [1,0,0,0]
                    for t,group in enumerate(groups):
                        if not group:
                            continue
                        @cache
                        def seq(remaining):
                            if not remaining:
                                return (1,0,0,0)
                            total = [0,0,0,0]
                            choices = (remaining,) if t>=n_arcs else subsets(remaining)
                            for first in choices:
                                tail = remaining^first
                                for bits,obs,sides in local[t]:
                                    same = [v for v,port in zip(bits,sides) if port==t]
                                    if any(not v&remaining for v in same) or not any(v&first for v in same):
                                        continue
                                    if len(same) == 3:
                                        front = [bool(v&first) for v in bits]
                                        if all(front):
                                            continue
                                        allowed = front.count(front[2]) == 1
                                    else:
                                        ports = tuple((port,int(port==t and bool(v&tail)))
                                                      for v,port in zip(bits,sides))
                                        allowed = 2 in g.outgroups(ports)
                                    if allowed != obs:
                                        break
                                else:
                                    children = network(first)
                                    for e,ways_left in enumerate(seq(tail)):
                                        total[min(e+1,3)] += children*ways_left
                            return tuple(total)
                        ways = combine(ways,seq(group))
                        seq.cache_clear()
                        if not any(ways):
                            break
                    result += ways[3]
        return result
    return network((1 << len(names))-1)
