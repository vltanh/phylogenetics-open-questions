"""Infer a planar galled bloblet by triangulating a polygon with optional vertices."""
from dataclasses import dataclass
from itertools import combinations
from math import comb
from blob import PAIRINGS, pair, present_splits, nontrivial, quartet_bit


def validate(taxa, table):
    labels = tuple(sorted(taxa))
    allowed = set(labels)
    n = len(labels)
    if n < 4 or len(allowed) != n:
        raise ValueError("need at least four distinct taxa")
    if len(table) != comb(n, 4) or any(
        len(key) != 4 or key != tuple(sorted(set(key))) or not allowed.issuperset(key)
        or type(mask) is not int or mask not in range(1, 7) for key, mask in table.items()
    ):
        raise ValueError("need complete quartet support with one or two displayed trees per row")
    return labels


def observed_order(taxa, table):
    """Pairs opposite on a double quartet are precisely the non-neighbors."""
    near = {x: set(taxa)-{x} for x in taxa}
    for q, mask in table.items():
        if mask.bit_count() == 2:
            for a,b in PAIRINGS[(7 ^ mask).bit_length()-1]:
                near[q[a]].discard(q[b])
                near[q[b]].discard(q[a])
    if any(len(ns) != 2 for ns in near.values()):
        raise ValueError("the unexcluded pairs are not a cycle")
    order = [taxa[0], min(near[taxa[0]])]
    seen = set(order)
    while True:
        nxt, = near[order[-1]] - {order[-2]}
        if nxt in seen:
            if nxt != order[0] or len(seen) != len(taxa):
                raise ValueError("the unexcluded pairs are disconnected")
            return tuple(order)
        seen.add(nxt)
        order.append(nxt)


def ports(n, pos):
    left, odd = divmod(pos, 2)
    return (left, (left+1) % n) if odd else (left,)


def images(n, a, b):
    return frozenset(pair(i,j) for i in ports(n,a) for j in ports(n,b) if nontrivial(i,j,n))


def boundary(n, a, b):
    return frozenset(pair(i,j) for i,j in combinations(ports(n,a)+ports(n,b), 2)
                     if nontrivial(i,j,n))


@dataclass(frozen=True)
class State:
    score: int
    pieces: int
    left: object = None
    right: object = None
    mid: int = -1


def chart(n, target, end):
    memo = {}
    for dist in range(1, end+1):
        for a in range(end-dist+1):
            b = a + dist
            if dist == 1 or (dist == 2 and a % 2 == 0):
                # An interval between adjacent ordinary vertices omits the optional vertex.
                memo[a,b] = {frozenset(): State(0,1)}
            if (a or b < end) and not (a % 2 or b % 2):
                continue
            edge = images(n,a,b)
            if not edge <= target:
                continue
            visible = boundary(n,a,b)
            out = memo.setdefault((a,b), {})
            for c in range(a+1,b):
                for A,l in memo.get((a,c), {}).items():
                    for B,r in memo.get((c,b), {}).items():
                        joined = A | B | edge
                        score = l.score + r.score + len(joined) - len(A) - len(B)
                        count = l.pieces + r.pieces
                        key = joined & visible
                        old = out.get(key)
                        if old is None or (score, -count) > (old.score, -old.pieces):
                            out[key] = State(score,count,l,r,c)
    return min((state for state in memo.get((0,end), {}).values()
                if state.score == len(target)), key=lambda s: s.pieces, default=None)


def triangles(end, root):
    todo = [(0, end, root)]
    while todo:
        a,b,state = todo.pop()
        c = state.mid
        if c >= 0:
            yield (a,c,b)
            todo.extend(((a,c,state.left), (c,b,state.right)))


@dataclass(frozen=True)
class Polygon:
    order: tuple
    faces: tuple

    @property
    def hybrids(self):
        return tuple(sorted({a//2 for face in self.faces for a in face if a%2}))

    def dual(self):
        """Vertices are numbered leaf first, then triangle, then hybrid."""
        n = len(self.order)
        h = {x: n + len(self.faces) + i for i,x in enumerate(self.hybrids)}
        edges = [(i,u) for i,u in h.items()]
        arcs = []
        pending = {}
        for node, face in enumerate(self.faces, n):
            for side in combinations(face,2):
                if side in pending:
                    edges.append((pending.pop(side),node))
                else:
                    pending[side] = node
        for (a,b), node in pending.items():
            index = n-1 if a == 0 and b >= 2*n-2 else a//2
            if index in h:
                arcs.append((node,h[index]))
            else:
                edges.append((index,node))
        return edges, arcs

    def support(self):
        n = len(self.order)
        return {key for face in self.faces for i,j in combinations(face,2)
                for key in images(n,i,j)}


def support_quartets(order, target):
    """Read all displayed resolutions by testing rectangles of gap pairs."""
    n = len(order)
    sums = [[0]*(n+1) for _ in range(n+1)]
    for x in range(n):
        for y in range(n):
            sums[x+1][y+1] = (sums[x][y+1] + sums[x+1][y] - sums[x][y]
                              + (pair(x,y) in target))

    def rect(a,b,c,d):
        # Half-open integer ranges [a,b) and [c,d).
        return sums[b][d] - sums[b][c] - sums[a][d] + sums[a][c]

    for i,j,k,l in combinations(range(n), 4):
        mask = 0
        a,b,c,d = order[i],order[j],order[k],order[l]
        if rect(j+1,k+1,l+1,n) or rect(j+1,k+1,0,i+1):
            mask |= quartet_bit(a,b,c,d)
        if rect(i+1,j+1,k+1,l+1):
            mask |= quartet_bit(a,d,b,c)
        yield tuple(sorted((a,b,c,d))), mask


def infer(taxa, table):
    """Return a realization with minimum number of hybrid leaves."""
    labels = validate(taxa, table)
    n = len(labels)
    order = observed_order(labels, table)
    target = present_splits(order, table)
    if any(table[q] != mask for q,mask in support_quartets(order, target)):
        raise ValueError("inconsistent circular split support")
    results = []
    for end in (2*n-2, 2*n-1):
        answer = chart(n, target, end)
        if answer:
            results.append(Polygon(order, tuple(triangles(end,answer))))
    if not results:
        raise ValueError("no galled outer-labeled planar bloblet realizes the table")
    return min(results, key=lambda obj: len(obj.hybrids))
