"""Certify and decode locally reliable splits from positive integer quartet weights.

Each quartet is an increasing 4-tuple. Codes 0,1,2 identify the mate of the
first taxon at positions 1,2,3. An unmeasured quartet is omitted.
"""
from itertools import combinations


def side(mask, n):
    if not 0 < mask < (1 << n)-1:
        raise ValueError("split sides must be nonempty proper subsets")
    return mask ^ ((1 << n)-1) if mask & 1 else mask


def crossing(s,t,n):
    u = (1 << n)-1
    return all((s&t,s&(u^t),(u^s)&t,u^(s|t)))


def demand(mask,q):
    bits = [(mask >> i)&1 for i in q]
    if sum(bits) != 2:
        return None
    return bits[1:].index(bits[0])


def validate(n,weights):
    if n < 4:
        raise ValueError("at least four taxa required")
    for q,w in weights.items():
        if len(q)!=4 or tuple(sorted(set(q)))!=q or q[0]<0 or q[-1]>=n:
            raise ValueError("quartets must be increasing and on the specified labels")
        if not isinstance(w,int) or w<=0:
            raise ValueError("use positive integer weights; omit missing quartets")


def conflict_items(s,t,weights):
    return [(q,w) for q,w in weights.items()
            if len({((s>>a)&1,(t>>a)&1) for a in q}) == 4]


def loads(items):
    """Bit j is set exactly when a subset has total weight j."""
    bits = 1
    for _,w in items:
        bits |= bits << w
    return bits


def indistinguishable(weights,n,s,t,b_s,b_t,*,witness=False):
    """Decide whether one observed table can pass both crossing-split budgets."""
    validate(n,weights)
    s,t = side(s,n),side(t,n)
    if (not crossing(s,t,n) or type(b_s) is not int or type(b_t) is not int
            or min(b_s,b_t)<0):
        raise ValueError("two crossing splits and nonnegative budgets required")
    items = conflict_items(s,t,weights)
    total = sum(w for _,w in items)
    low,high = max(0,total-b_t),min(total,b_s)
    if low>high:
        return None if witness else False
    achieved = loads(items)
    possible = (achieved>>low)&((1 << (high-low+1))-1)
    if not witness:
        return bool(possible)
    if not possible:
        return None
    goal = low+(possible & -possible).bit_length()-1
    # Backtrack through the first item achieving each reachable load.
    parent = {0:None}
    for q,w in items:
        for v in list(parent):
            if v+w<=goal and v+w not in parent:
                parent[v+w] = q,v
        if goal in parent:
            break
    paid_s = set()
    while goal:
        q,goal = parent[goal]
        paid_s.add(q)
    result = {}
    for q in weights:
        a,b = demand(s,q),demand(t,q)
        result[q] = b if q in paid_s else a if a is not None else b if b is not None else 0
    return result


def threshold(weights,n,s,t):
    validate(n,weights)
    if not crossing(side(s,n),side(t,n),n):
        raise ValueError("threshold requires a crossing pair")
    items = conflict_items(s,t,weights)
    total = sum(w for _,w in items)
    nearest = (loads(items)&((1 << (total//2+1))-1)).bit_length()-1
    return total-nearest


def errors(split,weights,table):
    if set(weights)!=set(table) or any(c not in (0,1,2) for c in table.values()):
        raise ValueError("one resolved topology is required for each observed quartet")
    return sum(w for q,w in weights.items() if (c:=demand(split,q)) is not None and c!=table[q])


def capacities(n,budgets):
    out={}
    for s,b in budgets.items():
        if type(b) is not int or b<0:
            raise ValueError("budgets are nonnegative integers")
        v=side(s,n)
        if v in out:
            raise ValueError("duplicate complementary splits")
        out[v]=b
    return out


def calibrate(n,weights,budgets):
    """Return None if universal local recovery is possible; otherwise exhibit ambiguity."""
    validate(n,weights)
    limits=capacities(n,budgets)
    for s,t in combinations(limits,2):
        if crossing(s,t,n):
            result=indistinguishable(weights,n,s,t,limits[s],limits[t],witness=True)
            if result is not None:
                return (s,t,result)
    return None


def decode(n,weights,budgets,table):
    """Form the least-resolved tree displaying all currently passing nominees.

    An incompatible observed list raises ValueError; universal calibration can
    be performed once beforehand for all future observation tables.
    """
    validate(n,weights)
    accepted={s for s,b in capacities(n,budgets).items() if errors(s,weights,table)<=b}
    if any(crossing(a,b,n) for a,b in combinations(accepted,2)):
        raise ValueError("observed passing splits are incompatible")
    # Trivial splits are automatic. Orient all others away from taxon 0.
    clades={s for s in accepted if 2<=s.bit_count()<=n-2}
    full=(1 << n)-1
    nodes=clades|{1<<a for a in range(n)}|{full}
    children={v:[] for v in nodes}
    for v in nodes-{full}:
        near=min((w for w in nodes if w!=v and (v&w)==v),key=int.bit_count)
        children[near].append(v)
    trees={}
    for v in sorted(nodes,key=int.bit_count):
        trees[v]=v.bit_length()-1 if not children[v] else tuple(trees[k] for k in sorted(children[v]))
    return trees[full]
