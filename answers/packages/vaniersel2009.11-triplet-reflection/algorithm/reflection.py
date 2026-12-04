"""Exact rooted triplet reflection by anchor reduction and bounded-frontier search.

A profile is a dictionary from sorted triples to sets of allowed outgroup labels.
Equality is required on every triple. Taxon labels are distinct sortable objects.
"""
from collections import deque
from dataclasses import dataclass
from itertools import combinations


def check_input(taxa, profile):
    ordered = sorted(taxa)
    if len(set(ordered)) != len(ordered):
        return False
    expected = set(combinations(ordered,3))
    return set(profile) == expected and all(set(profile[q]) and set(profile[q]) <= set(q)
                                           for q in expected)


def anchored_blocks(taxa, profile, anchor):
    """Return the ordered clades off the root-to-anchor path, or None."""
    remaining = set(taxa)-{anchor}
    relation = {}
    for x,y in combinations(sorted(remaining),2):
        values = profile[tuple(sorted((anchor,x,y)))]
        if len(values) != 1:
            raise ValueError("anchor occurs in an ambiguous cell")
        out, = values
        relation[x,y] = out
        relation[y,x] = out
    blocks = []
    while remaining:
        # The earliest entire equality class has no strictly earlier member.
        block = {x for x in remaining if not any(relation[x,y]==y for y in remaining-{x})}
        if not block:
            return None
        if any(relation[x,y]!=anchor for x,y in combinations(block,2)):
            return None
        if any(relation[x,y]!=x for x in block for y in remaining-block):
            return None
        blocks.append(frozenset(block))
        remaining -= block
    order = {x:i for i,b in enumerate(blocks) for x in b}
    order[anchor] = len(blocks)
    for q,values in profile.items():
        ranks = [order[x] for x in q]
        if len(set(ranks)) == 1:
            continue
        if len(set(ranks)) == 2:
            winner = next(x for x in q if ranks.count(order[x]) == 1)
        else:
            winner = min(q,key=order.get)
        if set(values) != {winner}:
            return None
    return tuple(blocks)


@dataclass(frozen=True)
class Core:
    taxa: tuple


@dataclass(frozen=True)
class Anchor:
    leaf: object
    children: tuple


def reduce_instance(taxa, profile):
    taxa = tuple(sorted(taxa))
    if not taxa or not check_input(taxa,profile):
        return None
    if len(taxa) <= 2:
        return Core(taxa)
    ambiguous = {x for q,values in profile.items() if len(values)>1 for x in q}
    cold = set(taxa)-ambiguous
    if not cold:
        return Core(taxa)
    d = min(cold)
    groups = anchored_blocks(taxa,profile,d)
    if groups is None:
        return None
    children = []
    for b in groups:
        local = {q:values for q,values in profile.items() if set(q)<=b}
        child = reduce_instance(b,local)
        if child is None:
            return None
        children.append(child)
    return Anchor(d,tuple(children))


def initial(n):
    entries = []
    for q in combinations(range(n),3):
        slots = [0]*n
        for i,x in enumerate(q):
            slots[x] = 1<<i
        entries.append(frozenset([tuple(slots)]))
    return n,tuple(entries)


def join_tokens(a,b):
    if not a or not b:
        return a or b
    if a|b != 7:
        return a|b
    singleton = a if a.bit_count()==1 else b
    return 8+singleton.bit_length()-1


def advance(state,op):
    width,entries = state
    kind,i,j = op
    retained = [a for a in range(width) if a not in (i,j)]
    output = []
    for alternatives in entries:
        updated = set()
        for row in alternatives:
            rest = tuple(row[a] for a in retained)
            if kind == "join":
                updated.add(rest+(join_tokens(row[i],row[j]),))
            else:
                updated.add(rest+(row[i],0))
                updated.add(rest+(0,row[i]))
        output.append(frozenset(updated))
    return width+(-1 if kind=="join" else 1),tuple(output)


def masks(state):
    """Already fully resolved alternatives can never be lost on extension."""
    return tuple(sum(1<<i for i in range(3) if any(8+i in row for row in choices))
                 for choices in state[1])


def search(taxa, profile, width_limit=None):
    """Return a reverse construction word. Default bound decides uncapped reflection.

    The reference breadth-first search stores visited states and parents for
    traceback. The polynomial-space bound in the paper uses bounded reachability.
    """
    taxa = tuple(sorted(taxa))
    if not taxa or not check_input(taxa,profile):
        return None
    n = len(taxa)
    target = tuple(sum(1<<q.index(x) for x in profile[q]) for q in combinations(taxa,3))
    extra = sum(len(v)-1 for v in profile.values())
    width_limit = n+3*extra if width_limit is None else width_limit
    if width_limit < n:
        return None
    start = initial(n)
    queue = deque([start])
    parent = {start:None}
    while queue:
        state = queue.popleft()
        w = state[0]
        if w==1 and masks(state)==target:
            history = []
            while parent[state] is not None:
                state,op = parent[state]
                history.append(op)
            return tuple(reversed(history))
        ops = [("join",i,j) for i,j in combinations(range(w),2)]
        if w<width_limit:
            ops.extend(("split",i,-1) for i in range(w))
        for op in ops:
            nxt = advance(state,op)
            if nxt not in parent and all(not x & ~y for x,y in zip(masks(nxt),target)):
                parent[nxt] = state,op
                queue.append(nxt)
    return None


def realize(taxa,profile):
    """A scaffold of exact core witnesses, or None if the profile is infeasible."""
    plan = reduce_instance(taxa,profile)
    def build(task):
        if isinstance(task,Core):
            local = {q:v for q,v in profile.items() if set(q)<=set(task.taxa)}
            word = search(task.taxa,local)
            return ("core",task.taxa,word) if word is not None else None
        if task is None:
            return None
        kids = tuple(build(c) for c in task.children)
        return ("spine",task.leaf,kids) if all(c is not None for c in kids) else None
    return build(plan)


def construct_network(taxa,profile):
    """Return (leaf order, root, arcs) with leaf IDs indexing the order."""
    from replay import graph,simplify
    taxa=tuple(sorted(taxa))
    plan=realize(taxa,profile)
    if plan is None:
        return None
    labels={x:i for i,x in enumerate(taxa)}
    fresh=len(taxa)
    arcs=[]
    def allocate():
        nonlocal fresh
        fresh+=1
        return fresh-1
    def build(task):
        if task[0]=="core":
            _,names,word=task
            root,edges=graph(len(names),word)
            name={i:labels[x] for i,x in enumerate(names)}
            for a,b in edges:
                for v in (a,b):
                    if v not in name:
                        name[v]=allocate()
            arcs.extend((name[a],name[b]) for a,b in edges)
            return name[root]
        _,d,kids=task
        node=labels[d]
        for kid in reversed(kids):
            top=allocate()
            arcs.extend(((top,build(kid)),(top,node)))
            node=top
        return node
    root=build(plan)
    root,arcs=simplify(len(taxa),root,arcs)
    return taxa,root,arcs
