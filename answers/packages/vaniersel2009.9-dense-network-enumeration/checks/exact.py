"""Independent labelled graph oracle on three taxa, and full switching oracle at level one."""
from collections import Counter
from functools import cache
from itertools import combinations,permutations,product


def ancestors_out(edges,root,leafs):
    parents = {}
    for a,b in edges:
        parents.setdefault(b,[]).append(a)
    keys = tuple(parents)
    out = 0
    for sel in product(*(parents[x] for x in keys)):
        up = dict(zip(keys,sel))
        chains = []
        for x in leafs:
            y = x
            trace = {y}
            while y != root:
                y = up[y]
                trace.add(y)
            chains.append(trace)
        for i in range(3):
            if (chains[(i+1)%3] & chains[(i+2)%3])-chains[i]:
                out |= 1 << i
    return out


def rank_two_three(by_cost=False):
    """Enumerate topological orders and degree-constrained arcs, never generators."""
    result = Counter()
    for rank in (0,1,2):
        n = 2+2*rank
        leaf = tuple(range(n,n+3))
        todo = {1:rank,2:rank} # add one further tree vertex below
        todo[1] += 1
        types, cap, edges, unique = [0],[2],[],{}
        def step():
            if len(types) == n:
                donors = [v for v,c in enumerate(cap) for _ in range(c)]
                if len(donors) != 3:
                    return
                groups = [[i for i,t in enumerate(types) if t==u] for u in (1,2)]
                # On three taxa any reduced nontrivial blob must have all
                # three leaves as its exits, with no other internal vertex.
                if rank:
                    for cut in range(n):
                        seen = {next(x for x in range(n) if x != cut)}
                        while True:
                            ends = {v for a,b in edges if cut not in (a,b)
                                    and (a in seen or b in seen) for v in (a,b)}
                            if ends <= seen:
                                break
                            seen |= ends
                        if len(seen) != n-1:
                            return
                for order in set(permutations(donors)):
                    full = edges+list(zip(order,leaf))
                    images = []
                    for a,b in product(*[permutations(group) for group in groups]):
                        mapping = {v:i for i,v in enumerate([0]+list(a)+list(b))}
                        mapping.update({v:v for v in leaf})
                        images.append(tuple(sorted((mapping[u],mapping[v]) for u,v in full)))
                    key = min(images)
                    if key not in unique:
                        unique[key] = ancestors_out(full,0,leaf)
                return
            v = len(types)
            for ind,out in ((1,2),(2,1)):
                if not todo[ind]:
                    continue
                for par in combinations([i for i,c in enumerate(cap) if c],ind):
                    for a in par:
                        cap[a] -= 1
                        edges.append((a,v))
                    todo[ind] -= 1
                    types.append(ind)
                    cap.append(out)
                    step()
                    cap.pop()
                    types.pop()
                    todo[ind] += 1
                    for a in par:
                        cap[a] += 1
                        edges.pop()
        step()
        result.update((rank,mask) if by_cost else mask for mask in unique.values())
    return result


def partitions(items):
    if not items:
        yield ()
        return
    x,*rest=items
    for part in partitions(rest):
        yield ((x,),)+part
        for i,group in enumerate(part):
            yield part[:i]+((x,)+group,)+part[i+1:]


def attach(side,base=None):
    for child in reversed(side):
        base = child if base is None else (child,base)
    return base


def merge(a,b):
    return b if a is None else a if b is None else (a,b)


def restrict_tree(tree,leaves):
    if isinstance(tree,int):
        return tree if tree in leaves else None
    return merge(*(restrict_tree(child,leaves) for child in tree))


@cache
def families(taxa,mode):
    """One entry per labelled network, storing its set of full switched trees."""
    if len(taxa)==1:
        return ((taxa[0],),)
    result = []
    for part in partitions(taxa):
        m = len(part)
        if m<2 or (mode=='tree' and m!=2):
            continue
        shapes = []
        if m==2:
            shapes.append(((0,1),))
        if mode!='tree' and (m>2 or mode=='binary'):
            for bot,*remaining in permutations(range(m)):
                for i in range(1,m):
                    left,right=remaining[:i],remaining[i:]
                    if min(remaining) not in left:
                        continue
                    shapes.append((merge(attach(left,bot),attach(right)),
                                   merge(attach(left),attach(right,bot))))
        for kids in product(*(families(t,mode) for t in part)):
            for root in shapes:
                def subst(v,chosen):
                    return chosen[v] if isinstance(v,int) else tuple(subst(t,chosen) for t in v)
                result.append(tuple({subst(t,chosen) for chosen in product(*kids) for t in root}))
    return tuple(result)


def histogram(n,mode):
    taxa = tuple(range(n))
    cells = list(combinations(taxa,3))
    counts = Counter()
    for trees in families(taxa,mode):
        profile = 0
        for t in trees:
            for i,q in enumerate(cells):
                a,b=restrict_tree(t,q)
                out=a if isinstance(a,int) else b
                profile |= 1 << (3*i+q.index(out))
        counts[profile] += 1
    return counts
