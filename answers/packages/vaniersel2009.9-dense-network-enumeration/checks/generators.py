"""Enumerate directed binary blob generators, retaining parallel-edge symmetries."""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations_with_replacement, permutations, product


def renamings(groups):
    order = [v for group in groups for v in group]
    for choices in product(*(permutations(group) for group in groups)):
        image = (v for group in choices for v in group)
        yield dict(zip(order,image))


def biconnected(n, arcs):
    adj = [set() for _ in range(n)]
    for a,b in arcs:
        adj[a].add(b)
        adj[b].add(a)
    for cut in range(n):
        start = int(cut == 0)
        reached = {start,cut}
        queue = [start]
        while queue:
            for v in adj[queue.pop()] - reached:
                reached.add(v)
                queue.append(v)
        if len(reached) != n:
            return False
    return True


class Generator:
    def __init__(self, types, arcs):
        self.types = types
        self.arcs = arcs
        self.sinks = tuple(i for i,t in enumerate(types) if t == "sink")
        self.ports = len(arcs) + len(self.sinks)
        groups = [[i for i,t in enumerate(types) if t == typ]
                  for typ in ("root","tree","inner","sink")]
        by_pair = defaultdict(list)
        for i,e in enumerate(arcs):
            by_pair[e].append(i)
        self.parallel = tuple(tuple(v) for v in by_pair.values() if len(v)>1)
        self.actions = []
        for ren in renamings(groups):
            mapped = [(ren[a],ren[b]) for a,b in arcs]
            if Counter(mapped) != Counter(arcs):
                continue
            targets = [by_pair[(ren[a],ren[b])] for a,b in by_pair]
            for choice in product(*(permutations(v) for v in targets)):
                action = [None]*self.ports
                for src,dst in zip(by_pair.values(),choice):
                    for a,b in zip(src,dst):
                        action[a] = b
                for i,v in enumerate(self.sinks):
                    action[len(arcs)+i] = len(arcs)+self.sinks.index(ren[v])
                self.actions.append(tuple(action))

    @cache
    def outgroups(self, ports):
        """Read a local three-label switching after erasing unmarked exits.
        ports gives (side, relative position) in the order of the three labels.
        Coinciding positions are two labels in one pendant subnetwork.
        """
        if len(set(ports)) == 2:
            return frozenset(i for i,p in enumerate(ports) if ports.count(p) == 1)
        if len(set(ports)) < 3:
            raise ValueError("all three taxa require the child subproblem")
        parents = defaultdict(list)
        for side,(a,b) in enumerate(self.arcs):
            prev = a
            for _,i in sorted((pos,i) for i,(s,pos) in enumerate(ports) if s == side):
                node = ("branch",i)
                parents[node].append(prev)
                parents[("leaf",i)].append(node)
                prev = node
            parents[b].append(prev)
        for i,(s,pos) in enumerate(ports):
            if s >= len(self.arcs):
                parents[("leaf",i)].append(self.sinks[s-len(self.arcs)])
        result = set()
        keys = tuple(parents)
        for choice in product(*(parents[v] for v in keys)):
            up = dict(zip(keys,choice))
            paths = []
            for i in range(3):
                v = ("leaf",i)
                seen = {v}
                while v in up:
                    v = up[v]
                    seen.add(v)
                paths.append(seen)
            for i in range(3):
                if (paths[(i+1)%3] & paths[(i+2)%3]) - paths[i]:
                    result.add(i)
        return frozenset(result)


@cache
def generators(rank):
    found = {}
    for c in range(1,rank+1):
        counts = {"tree":rank+c-2,"inner":rank-c,"sink":c}
        types = ["root"]
        arcs = []
        capacity = [2]
        def visit():
            if not any(counts.values()):
                if any(capacity) or not biconnected(len(types),arcs):
                    return
                canonical_types = ("root",)+tuple(t for t in ("tree","inner","sink")
                                                  for v in types if t == v)
                groups = [[i for i,t in enumerate(types) if t == typ]
                          for typ in ("root","tree","inner","sink")]
                canon = [i for g in groups for i in g]
                key = min(tuple(sorted((canon.index(ren[a]),canon.index(ren[b])) for a,b in arcs))
                          for ren in renamings(groups))
                sig = (canonical_types,key)
                if sig not in found:
                    found[sig] = Generator(*sig)
                return
            for kind,indegree,outdegree in (("tree",1,2),("inner",2,1),("sink",2,0)):
                if not counts[kind]:
                    continue
                for par in combinations_with_replacement(range(len(types)),indegree):
                    if any(par.count(a)>capacity[a] for a in par):
                        continue
                    node = len(types)
                    counts[kind] -= 1
                    for a in par:
                        capacity[a] -= 1
                        arcs.append((a,node))
                    types.append(kind)
                    capacity.append(outdegree)
                    visit()
                    capacity.pop()
                    types.pop()
                    for a in par:
                        capacity[a] += 1
                        arcs.pop()
                    counts[kind] += 1
        visit()
    return tuple(found.values())
