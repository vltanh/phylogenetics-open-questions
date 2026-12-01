"""Component and rooted-triple construction. The home-partition step uses enumeration here."""
from itertools import combinations, combinations_with_replacement, product
from overlap import canonical, fork, labels


def clusters(t):
    if isinstance(t,int):
        return {frozenset((t,))}
    return clusters(t[0]) | clusters(t[1]) | {labels(t)}


def rooted_triples(t):
    cl = clusters(t)
    result = set()
    for three in combinations(sorted(labels(t)),3):
        for a,b in combinations(three,2):
            z = next(v for v in three if v not in (a,b))
            if any(a in c and b in c and z not in c for c in cl):
                result.add((a,b,z))
    return result


def build(symbols, triples):
    if not symbols:
        return None
    if len(symbols)==1:
        return next(iter(symbols))
    adj = {v:set() for v in symbols}
    for a,b,c in triples:
        if {a,b,c}<=symbols:
            adj[a].add(b)
            adj[b].add(a)
    groups = []
    remaining = set(symbols)
    while remaining:
        todo = [remaining.pop()]
        found = set(todo)
        while todo:
            others = adj[todo.pop()] & remaining
            todo.extend(others)
            remaining.difference_update(others)
            found.update(others)
        groups.append(found)
    if len(groups)==1:
        return None
    trees = [build(g,triples) for g in groups]
    if None in trees:
        return None
    result=trees[0]
    for t in trees[1:]:
        result=fork(result,t)
    return result


def compatible_switches(tree, home, parents, slots):
    observed, cl, triples = labels(tree), clusters(tree), rooted_triples(tree)
    r=len(parents)
    answers=set()
    for switches in product((0,1),repeat=r):
        desc = [set(h & observed) for h in home]
        blocks = [{v:frozenset((v,)) for v in ds} for ds in desc]
        for j in range(r,0,-1):
            if not desc[j]:
                continue
            if frozenset(desc[j]) not in cl:
                break
            index=switches[j-1]
            donor=parents[j-1][index]
            blocks[donor][slots[j-1][index]]=frozenset(desc[j])
            desc[donor].update(desc[j])
        else:
            local=[]
            for row in blocks:
                constraints=set()
                for x,y,z in combinations(sorted(row),3):
                    rep={v:min(row[v]) for v in (x,y,z)}
                    for a,b,c in ((x,y,z),(x,z,y),(y,z,x)):
                        u,v=sorted((rep[a],rep[b]))
                        if (u,v,rep[c]) in triples:
                            constraints.add((a,b,c))
                local.append(frozenset(constraints))
            answers.add(tuple(local))
    return answers


def assemble(taxa, local, slots):
    """Replace each artificial leaf by its incident reticulation, then remove unary nodes."""
    nxt=max(taxa)+1
    retics=list(range(nxt,nxt+len(slots)))
    nxt+=len(slots)
    targets={s:v for v,pair in zip(retics,slots) for s in pair}
    arcs=set()
    def add(t):
        nonlocal nxt
        if isinstance(t,int):
            return targets.get(t,t)
        u=nxt
        nxt+=1
        a,b=add(t[0]),add(t[1])
        arcs.update(((u,a),(u,b)))
        return u
    root=add(local[0])
    for v,t in zip(retics,local[1:]):
        arcs.add((v,add(t)))
    while True:
        vertices=set(taxa)|{root}|{v for e in arcs for v in e}
        for v in vertices-taxa:
            ins=[a for a,b in arcs if b==v]
            outs=[b for a,b in arcs if a==v]
            if len(outs)!=1 or len(ins)>1:
                continue
            arcs.difference_update([(v,outs[0]),*((u,v) for u in ins)])
            if ins:
                arcs.add((ins[0],outs[0]))
            else:
                root=outs[0]
            break
        else:
            return root,vertices,arcs


def solve_components(trees,k):
    if not trees or k<0:
        raise ValueError("expected a nonempty profile and nonnegative budget")
    profile={canonical(t) for t in trees}
    taxa=frozenset().union(*(labels(t) for t in profile))
    order=sorted(taxa)
    for r in range(k+1):
        slots=[(max(taxa)+1+2*j,max(taxa)+2+2*j) for j in range(r)]
        domains=[list(combinations_with_replacement(range(j),2)) for j in range(1,r+1)]
        for parents in product(*domains):
            outgoing=[set() for _ in range(r+1)]
            for pair,markers in zip(parents,slots):
                for u,s in zip(pair,markers):
                    outgoing[u].add(s)
            for homes in product(range(r+1),repeat=len(taxa)):
                home=[set() for _ in range(r+1)]
                for x,c in zip(order,homes):
                    home[c].add(x)
                symbols=[a|b for a,b in zip(home,outgoing)]
                if not all(symbols):
                    continue
                choices=[compatible_switches(t,home,parents,slots) for t in profile]
                if not all(choices):
                    continue
                for combo in product(*choices):
                    local=[build(s,frozenset().union(*ts)) for s,ts in zip(symbols,zip(*combo))]
                    if None not in local:
                        return assemble(taxa,local,slots)
    return None
