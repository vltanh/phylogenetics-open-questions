"""Exact path placement under weighted absolute/squared loss or maximum error."""
from bisect import bisect_right
from dataclasses import dataclass
from fractions import Fraction

Q = Fraction


@dataclass(frozen=True)
class Moments:
    mass: Q = Q(0)
    first: Q = Q(0)
    second: Q = Q(0)
    low: Q = Q(0)
    high: Q = Q(0)

    def combine(self, other):
        if not self.mass:
            return other
        if not other.mass:
            return self
        return Moments(self.mass+other.mass, self.first+other.first, self.second+other.second,
                       min(self.low,other.low), max(self.high,other.high))

    def shifted(self, delta, sign=1):
        if not self.mass:
            return self
        a, b = sign*self.low+delta, sign*self.high+delta
        return Moments(self.mass, sign*self.first+delta*self.mass,
                       self.second+2*delta*sign*self.first+delta*delta*self.mass,
                       min(a,b), max(a,b))

    def center(self, kind):
        if not self.mass:
            return Q(0)
        return self.first/self.mass if kind == "square" else (self.low+self.high)/2

    def loss(self, x, kind):
        if not self.mass:
            return Q(0)
        if kind == "square":
            return self.mass*x*x-2*self.first*x+self.second
        return max(abs(x-self.low),abs(x-self.high))


class OrderStats:
    """Compressed keys with Fenwick prefix sums of weights and weighted values."""
    def __init__(self, keys):
        self.keys = sorted(set(keys))
        self.index = {v:i+1 for i,v in enumerate(self.keys)}
        self.weights = [Q(0)]*(len(self.keys)+1)
        self.moments = self.weights.copy()
        self.total = self.first = Q(0)

    def add(self, v, w):
        self.total += w
        self.first += w*v
        i = self.index[v]
        while i < len(self.weights):
            self.weights[i] += w
            self.moments[i] += w*v
            i += i & -i

    def prefix(self, x):
        i = bisect_right(self.keys,x)
        mass = moment = Q(0)
        while i:
            mass += self.weights[i]
            moment += self.moments[i]
            i -= i & -i
        return mass,moment

    def loss(self, x):
        mass,moment = self.prefix(x)
        return x*(2*mass-self.total)+self.first-2*moment


def median(groups):
    total = sum(tree.total for tree,shift in groups)
    if not total:
        return Q(0)
    def reached(x):
        return 2*sum(tree.prefix(x-shift)[0] for tree,shift in groups) >= total
    answers = []
    for tree,shift in groups:
        lo,hi = 0,len(tree.keys)
        while lo < hi:
            mid = (lo+hi)//2
            if reached(tree.keys[mid]+shift):
                hi = mid
            else:
                lo = mid+1
        if lo < len(tree.keys):
            answers.append(tree.keys[lo]+shift)
    return min(answers)


def edge_best(lo,hi,center,score):
    """center(L,R,reflect) fits one scalar to the shifted/optionally reflected sides."""
    A = center(Q(0),None,False)
    B = center(None,Q(0),False)
    position,pendant = (A-B)/2,(A+B)/2
    candidates = [(v,max(Q(0),center(-v,v,False))) for v in (lo,hi)]
    candidates.append((min(hi,max(lo,center(Q(0),Q(0),True))),Q(0)))
    if lo <= position <= hi and pendant >= 0:
        candidates.append((position,pendant))
    return min((score(p,h),p,h) for p,h in candidates)


def sweep(coords, rows, kind):
    """Rows at site j are (target distance minus off-path height, weight)."""
    if kind not in {"absolute","square","max"}:
        raise ValueError("loss must be absolute, square or max")
    if len(coords) != len(rows) or len(coords)<2 or any(a>b for a,b in zip(coords,coords[1:])):
        raise ValueError("an ordered path with at least one edge is required")
    events = [[(Q(y)+s,Q(y)-s,Q(w)) for y,w in row] for s,row in zip(coords,rows)]
    if any(w<0 for row in events for _,_,w in row):
        raise ValueError("weights must be nonnegative")
    if kind == "absolute":
        A = OrderStats(a for row in events for a,_,_ in row)
        B = OrderStats(b for row in events for _,b,_ in row)
        revB = OrderStats(-b for row in events for _,b,_ in row)
        for row in events:
            for _,b,w in row:
                B.add(b,w)
                revB.add(-b,w)
    else:
        suffix = [Moments() for _ in range(len(rows)+1)]
        left = Moments()
        for j in reversed(range(len(rows))):
            right = suffix[j+1]
            for _,b,w in events[j]:
                right = right.combine(Moments(w,w*b,w*b*b,b,b))
            suffix[j] = right
    best = None
    for j,(lo,hi) in enumerate(zip(coords,coords[1:])):
        if kind == "absolute":
            for a,b,w in events[j]:
                A.add(a,w)
                B.add(b,-w)
                revB.add(-b,-w)
            def center(la,rb,reflect):
                groups = []
                if la is not None:
                    groups.append((A,la))
                if rb is not None:
                    groups.append((revB if reflect else B,rb))
                return median(groups)
            def score(p,h):
                return A.loss(h+p)+B.loss(h-p)
        else:
            for a,_,w in events[j]:
                left = left.combine(Moments(w,w*a,w*a*a,a,a))
            right = suffix[j+1]
            def center(la,rb,reflect):
                group = Moments()
                if la is not None:
                    group = left.shifted(la)
                if rb is not None:
                    group = group.combine(right.shifted(rb,-1 if reflect else 1))
                return group.center(kind)
            def score(p,h):
                a,b = left.loss(h+p,kind),right.loss(h-p,kind)
                return a+b if kind=="square" else max(a,b)
        cost,p,h = edge_best(Q(lo),Q(hi),center,score)
        candidate = (cost,j,p,h)
        best = candidate if best is None else min(best,candidate)
    return best


def circular_order(distance, first, last):
    """Makarenkov–Leclerc Algorithm 1, with labels resolving exact ties."""
    pending = set(range(len(distance))) - {first,last}
    backwards = [last]
    while pending:
        a = backwards[-1]
        nxt = min(pending, key=lambda v:(distance[a][v]-distance[first][v],v))
        backwards.append(nxt)
        pending.remove(nxt)
    return [first,*reversed(backwards)]


def path_rows(tree, first, last, distance, weight):
    parent = {first:None}
    order = [first]
    for u in order:
        for v in tree[u]:
            if v != parent[u]:
                parent[v] = u
                order.append(v)
    path = []
    v = last
    while v is not None:
        path.append(v)
        v = parent[v]
    path.reverse()
    coords = [Q(0)]
    for u,v in zip(path,path[1:]):
        coords.append(coords[-1]+tree[u][v])
    path_set = set(path)
    rows = []
    for root in path:
        row = []
        todo = [(root,None,Q(0))]
        while todo:
            u,previous,height = todo.pop()
            if len(tree[u]) == 1:
                row.append((distance[u]-height,weight[u]))
            for v,length in tree[u].items():
                if v != previous and v not in path_set:
                    todo.append((v,u,height+length))
        rows.append(row)
    return path,coords,rows


def fit(distance, weights=None, *, first=0, last=None, kind="absolute"):
    """Return the circular order, fitted edges and incremental losses as exact fractions."""
    distance = [[Q(v) for v in row] for row in distance]
    n = len(distance)
    if (n<2 or any(len(row)!=n for row in distance) or any(distance[i][i] for i in range(n))
            or any(distance[i][j] != distance[j][i] or distance[i][j]<0
                   for i in range(n) for j in range(i))):
        raise ValueError("a nonnegative symmetric guide dissimilarity with zero diagonal is required")
    if weights is None:
        weights = [[Q(1)]*n for _ in range(n)]
    else:
        weights = [[Q(v) for v in row] for row in weights]
        if (len(weights)!=n or any(len(row)!=n for row in weights)
                or any(weights[i][j]!=weights[j][i] or weights[i][j]<0
                       for i in range(n) for j in range(n))):
            raise ValueError("a symmetric nonnegative weight matrix is required")
    last = n-1 if last is None else last
    if not (0<=first<n and 0<=last<n and first != last):
        raise ValueError("two different valid anchor labels are required")
    if kind not in {"absolute","square","max"}:
        raise ValueError("unknown loss")
    order = circular_order(distance,first,last)
    x,y = order[:2]
    tree = {x:{y:distance[x][y]},y:{x:distance[x][y]}}
    costs = []
    for j,new in enumerate(order[2:]):
        path,coords,rows = path_rows(tree,first,order[j+1],distance[new],weights[new])
        cost,i,p,h = sweep(coords,rows,kind)
        u,v = path[i:i+2]
        node = n+j
        left,right = p-coords[i],coords[i+1]-p
        del tree[u][v]
        del tree[v][u]
        tree[u][node],tree[v][node],tree[new] = left,right,{node:h}
        tree[node] = {u:left,v:right,new:h}
        costs.append(cost)
    edges = sorted((u,v,w) for u,ns in tree.items() for v,w in ns.items() if u<v)
    return order,edges,costs


if __name__=="__main__":
    import argparse,json
    from pathlib import Path
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data",type=Path)
    parser.add_argument("--loss",choices=("absolute","square","max"),default="absolute")
    data=parser.parse_args()
    obj=json.loads(data.data.read_text())
    order,edges,costs=fit(obj["distance"],obj.get("weights"),first=obj.get("first",0),
                          last=obj.get("last"),kind=data.loss)
    print(json.dumps({"order":order,"edges":edges,"insertion_losses":costs},default=str))
