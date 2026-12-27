"""Explicit reference-tree edit search for binary hybridization with incomplete leaf sets.

The bounded-treewidth MSO algorithm in the manuscript chooses attachment edges
with parameter-bounded logic. This small-instance implementation enumerates
their positions directly.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product


def fork(a, b):
    return tuple(sorted((a,b), key=repr))


def labels(t):
    if isinstance(t,int):
        return frozenset((t,))
    a,b = map(labels,t)
    if a & b:
        raise ValueError("tree leaves must have distinct labels")
    return a | b


def canonical(t):
    return t if isinstance(t,int) else fork(*map(canonical,t))


def reference(t, first_internal):
    edges = set()
    next_id = first_internal
    def visit(node):
        nonlocal next_id
        if isinstance(node,int):
            return node
        u = next_id
        next_id += 1
        edges.update((u,visit(sub)) for sub in node)
        return u
    root = visit(t)
    return root,next_id,sorted(edges)


def restrictions(vertices, arcs, root, taxa, domains):
    """Enumerate full switchings; prune unlabelled sinks and suppress unary roots."""
    parents = {v:[] for v in vertices}
    for u,v in arcs:
        parents[v].append(u)
    switches = [v for v in vertices if len(parents[v])==2]
    result = {domain:set() for domain in domains}
    for indices in product((0,1),repeat=len(switches)):
        excluded = {(parents[v][i],v) for v,i in zip(switches,indices)}
        children = {v:[] for v in vertices}
        for u,v in arcs-excluded:
            children[u].append(v)
        def visit(v, domain):
            if v in taxa:
                return v if v in domain else None
            sub = [t for w in children[v] if (t:=visit(w,domain)) is not None]
            if len(sub)==2:
                return fork(*sub)
            return sub[0] if sub else None
        for domain in domains:
            result[domain].add(visit(root,domain))
    return result


def acyclic(vertices, arcs):
    children = {v:[] for v in vertices}
    indegree = Counter()
    for u,v in arcs:
        children[u].append(v)
        indegree[v]+=1
    queue = [v for v in vertices if indegree[v]==0]
    count = 0
    while queue:
        u = queue.pop()
        count+=1
        for v in children[u]:
            indegree[v]-=1
            if indegree[v]==0:
                queue.append(v)
    return count==len(vertices)


def complete_degrees(vertices, embedded, root, leaves, reticulations):
    need_in = {v:0 if v==root else 2 if v in reticulations else 1 for v in vertices}
    need_out = {v:0 if v in leaves else 1 if v in reticulations else 2 for v in vertices}
    for u,v in embedded:
        need_out[u]-=1
        need_in[v]-=1
    if min(need_in.values())<0 or min(need_out.values())<0:
        return
    sources = [v for v in vertices if need_out[v]]
    def fill(i, joined):
        if i==len(sources):
            if all(d==0 for d in need_in.values()) and acyclic(vertices,joined):
                yield joined
            return
        u = sources[i]
        choices = [v for v in vertices if need_in[v]>0 and u!=v and (u,v) not in joined]
        for targets in combinations(choices,need_out[u]):
            for v in targets:
                need_in[v]-=1
            yield from fill(i+1,joined|{(u,v) for v in targets})
            for v in targets:
                need_in[v]+=1
    yield from fill(0,set(embedded))


def candidates(tree, taxa, r):
    anchor = labels(tree)
    oldroot,first,base = reference(tree,max(taxa)+1)
    a = len(taxa-anchor)
    fresh = list(range(first, first+a+2*r))
    vertices = set(taxa) | set(range(max(taxa)+1, first)) | set(fresh)
    # Re-name the fresh internal vertices in the order in which they occur
    # on the anchor's embedding, independently of labels of missing leaves.
    for length in range(len(fresh)+1):
        for assignment in combinations_with_replacement(range(len(base)),length):
            subdivisions = [[] for _ in base]
            for u,i in zip(fresh,assignment):
                subdivisions[i].append(u)
            embedded = set()
            for (u,v),path in zip(base,subdivisions):
                walk = [u,*path,v]
                embedded.update(zip(walk,walk[1:]))
            for root in [oldroot,*fresh[length:]]:
                for retic in combinations((v for v in fresh if v!=root),r):
                    for arcs in complete_degrees(vertices,embedded,root,taxa,set(retic)):
                        yield root,vertices,arcs


def solve(trees, k):
    """Return (root, vertex set, arcs) for a minimum feasible rank ≤k, or None."""
    if not trees or k<0:
        raise ValueError("expected nonempty trees and a nonnegative budget")
    profile = {canonical(t) for t in trees}
    domains = {t:labels(t) for t in profile}
    taxa = frozenset().union(*domains.values())
    anchor = max(profile,key=lambda t:len(domains[t]))
    if len(domains[anchor])==1:
        full = sorted(taxa)[0]
        for x in sorted(taxa)[1:]:
            full = fork(full,x)
        root,_,edges = reference(full,max(taxa)+1)
        return root,set(taxa)|{u for u,_ in edges},set(edges)
    demand = {domain:{t for t in profile if domains[t]==domain} for domain in set(domains.values())}
    if any(len(group)>2**k for group in demand.values()):
        return None
    for r in range(k+1):
        for root,vertices,arcs in candidates(anchor,taxa,r):
            groups = restrictions(vertices,arcs,root,taxa,demand)
            if all(group<=groups[domain] for domain,group in demand.items()):
                return root,vertices,arcs
    return None
