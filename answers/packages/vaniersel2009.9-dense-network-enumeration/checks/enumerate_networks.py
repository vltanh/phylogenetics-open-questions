"""Count, unrank, and sample reduced networks from dense positive triplets.

Triples (a,b,c) have outgroup c. The optional forbidden rows must be absent
in every switching. Counts and ranks distinguish labelled isomorphism classes.
"""
from bisect import bisect_right
from functools import cache
from itertools import combinations,product
from math import comb,prod

from generators import generators


class Family:
    def __init__(self):
        self.rules=[]
        self.ends=[]
        self.count=0

    def add(self, build, children=(), cost=0):
        children = tuple(children)
        weight=prod(c.count for c in children)
        if weight:
            self.count+=weight
            self.ends.append(self.count)
            self.rules.append((build, children, cost))

    def unrank(self,rank):
        if not 0<=rank<self.count:
            raise IndexError("rank outside the family")
        i=bisect_right(self.ends,rank)
        if i:
            rank-=self.ends[i-1]
        build,children,_=self.rules[i]
        values=[]
        for child in children:
            rank,local=divmod(rank,child.count)
            values.append(child.unrank(local))
        return build(*values)

    def __iter__(self):
        for i in range(self.count):
            yield self.unrank(i)

    def sample(self,rng):
        if not self.count:
            raise ValueError("empty family")
        return self.unrank(rng.randrange(self.count))

    def by_reticulations(self):
        """Index each nonempty cost class without materializing its networks."""
        @cache
        def split(family):
            result = {}
            for build, children, local in family.rules:
                start = Family()
                start.add(tuple, cost=local)
                prefix = {local: start}
                for child in children:
                    extended = {}
                    for used, partial in sorted(prefix.items()):
                        for cost, part in sorted(split(child).items()):
                            dest = extended.setdefault(used + cost, Family())
                            dest.add(lambda xs, x: xs + (x,), (partial, part))
                    prefix = extended
                for total, partial in sorted(prefix.items()):
                    dest = result.setdefault(total, Family())
                    dest.add(lambda xs, make=build: make(*xs), (partial,))
            return result

        try:
            return dict(sorted(split(self).items()))
        finally:
            split.cache_clear()


def homes(g):
    """Component after deleting incoming arcs to the generator reticulations."""
    entries={}
    todo=set(range(len(g.types)))
    retic_order=[]
    while todo:
        for v in sorted(todo):
            parents=[a for a,b in g.arcs if b==v]
            if all(a in entries for a in parents):
                entries[v]=v if g.types[v]!="tree" else entries[parents[0]]
                if g.types[v] in ("inner","sink"):
                    retic_order.append(v)
                todo.remove(v)
                break
        else:
            raise ValueError("cyclic generator")
    return tuple(reversed(retic_order)),tuple(entries[a] for a,b in g.arcs)+g.sinks


def dense_family(taxa,k,required,forbidden=()):
    names=tuple(sorted(set(taxa)))
    if not names or k<0:
        raise ValueError("expected nonempty taxa and a nonnegative level")
    bit={x:1<<i for i,x in enumerate(names)}
    all_taxa=(1<<len(names))-1
    required=set(required)
    forbidden=set(forbidden)
    if any(len(t) != 3 or len(set(t)) != 3 or not set(t)<=bit.keys() for t in required|forbidden):
        raise ValueError("invalid triplet")
    if len({frozenset(t) for t in required})!=comb(len(names),3):
        raise ValueError("positive observations must be dense")
    observations=[(tuple(bit[x] for x in t),sign)
                  for profile,sign in ((required,True),(forbidden,False)) for t in profile]
    positives=[(bit[a],bit[b],bit[c]) for a,b,c in required]
    gen_list=[(g,*homes(g)) for r in range(1,k+1) for g in generators(r)]

    @cache
    def sn(s):
        rows=[(a,b,c) for a,b,c in positives if (a|b|c)&s==a|b|c]
        atoms=[x for x in bit.values() if x&s]
        result={0,s,*atoms}
        for x,y in combinations(atoms,2):
            closed=x|y
            while True:
                old=closed
                for a,b,c in rows:
                    if c&closed and (a|b)&closed:
                        closed|=a|b
                if closed==old:
                    break
            result.add(closed)
        return frozenset(result)

    @cache
    def diffs(s):
        return frozenset(u^v for u in sn(s) for v in sn(s) if v&u==v)

    def home_sets(s,order):
        if not order:
            yield {0:s}
            return
        first,*rest=order
        for block in sorted(sn(s)):
            for result in home_sets(s^block,rest):
                result[first]=block
                yield result

    def side_sets(g,h,who):
        choices=[None]*g.ports
        def visit(t):
            if t==g.ports:
                yield tuple(choices)
                return
            owner=who[t]
            free=h[owner]
            for i in range(t):
                if who[i]==owner:
                    free^=choices[i]
            last=owner not in who[t+1:]
            candidates=(free,) if last else sorted(diffs(h[owner]))
            for v in candidates:
                if (v&free)!=v or v not in diffs(h[owner]) or (t>=len(g.arcs) and not v):
                    continue
                choices[t]=v
                yield from visit(t+1)
        yield from visit(0)

    @cache
    def network(s):
        result=Family()
        if s.bit_count()==1:
            result.add(lambda: ("leaf",names[s.bit_length()-1]))
            return result
        rows=[(q,sign) for q,sign in observations if all(v&s for v in q)]
        for a in sorted(sn(s)):
            b=s^a
            if not a&(s&-s) or not b or b not in sn(s):
                continue
            for q,sign in rows:
                flags=[bool(x&a) for x in q]
                if len(set(flags))==2 and (flags.count(flags[2])==1)!=sign:
                    break
            else:
                result.add(lambda x,y: ("fork",x,y),(network(a),network(b)))
        atoms=sorted(v for v in bit.values() if v&s)
        for g,order,who in gen_list:
            for h in home_sets(s,order):
                for sides in side_sets(g,h,who):
                    if sum(bool(v) for v in sides)<2 or any(sum(not sides[t] for t in par)>1 for par in g.parallel):
                        continue
                    where={v:t for t,group in enumerate(sides) for v in atoms if v&group}
                    assignment=tuple(where[v] for v in atoms)
                    if any(tuple(action[t] for t in assignment)<assignment for action in g.actions):
                        continue
                    local=[[] for _ in sides]
                    for q,sign in rows:
                        ports=tuple(where[v] for v in q)
                        if len(set(ports))==3:
                            if (2 in g.outgroups(tuple((t,0) for t in ports)))!=sign:
                                break
                        else:
                            owner=next(t for t in ports if ports.count(t)>=2)
                            local[owner].append((q,ports,sign))
                    else:
                        alternatives=[]
                        for t,group in enumerate(sides):
                            tails=diffs(h[who[t]])
                            @cache
                            def side(v):
                                sums=[Family() for _ in range(4)]
                                if not v:
                                    sums[0].add(tuple)
                                    return sums
                                choices=(v,) if t>=len(g.arcs) else sorted(sn(s))
                                for first in choices:
                                    if not first or first&v!=first or first not in sn(s):
                                        continue
                                    tail=v^first
                                    if tail not in tails:
                                        continue
                                    for q,ports,sign in local[t]:
                                        same=[x for x,u in zip(q,ports) if u==t]
                                        if any(not x&v for x in same) or not any(x&first for x in same):
                                            continue
                                        if len(same)==3:
                                            front=[bool(x&first) for x in q]
                                            if all(front):
                                                continue
                                            allowed=front.count(front[2])==1
                                        else:
                                            pos=tuple((u,int(u==t and bool(x&tail))) for x,u in zip(q,ports))
                                            allowed=2 in g.outgroups(pos)
                                        if allowed!=sign:
                                            break
                                    else:
                                        f=network(first)
                                        if f.count:
                                            for e,seq in enumerate(side(tail)):
                                                sums[min(3,e+1)].add(lambda x,rest: (x,)+rest,(f,seq))
                                return sums
                            alternatives.append([(e,f) for e,f in enumerate(side(group)) if f.count])
                            side.cache_clear()
                        for selection in product(*alternatives):
                            if sum(e for e,f in selection)>=3:
                                children=[f for e,f in selection]
                                result.add(lambda *seq,g=g: ("blob",g,seq),children,
                                           cost=len(order))
        return result
    return network(all_taxa)
