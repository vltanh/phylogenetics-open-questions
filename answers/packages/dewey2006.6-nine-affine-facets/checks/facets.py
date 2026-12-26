"""Exact native affine alignment hull with one exceptional residue."""

from dataclasses import dataclass
from itertools import combinations
from math import gcd


def determinant(a, b):
    return a[0] * b[1] - a[1] * b[0]


def subtract(a, b):
    return tuple(x-y for x,y in zip(a,b))


def dot(a, b):
    return sum(x*y for x,y in zip(a,b))


def primitive(vector):
    factor = gcd(*vector)
    return tuple(x//factor for x in vector)


def polygon(points):
    points = sorted(set(points))
    if len(points) <= 1:
        return tuple(points)

    def half(sequence):
        boundary = []
        for point in sequence:
            while len(boundary) >= 2:
                first, second = boundary[-2:]
                if determinant(subtract(second,first),subtract(point,first)) > 0:
                    break
                boundary.pop()
            boundary.append(point)
        return boundary

    return tuple(half(points)[:-1] + half(reversed(points))[:-1])


@dataclass(frozen=True)
class Instance:
    length: int
    uniform: int
    marked: int   # One-based exceptional position in the first row.

    def __post_init__(self):
        if not (1 <= self.marked <= self.length and 1 <= self.uniform):
            raise ValueError("use positive lengths and a valid marked position")

    @property
    def before(self):
        return self.marked-1

    @property
    def after(self):
        return self.length-self.marked

    @property
    def lower_break(self):
        return min(self.before,self.after)+1

    def diagonals(self, marked_matched):
        if marked_matched == 0:
            return 0,min(self.length-1,self.uniform)
        if marked_matched == 1:
            return 1,min(self.length,self.uniform)
        raise ValueError("single exceptional letter gives mismatch count 0 or 1")

    def upper_lines(self, mismatch):
        l,r = self.before,self.after
        if mismatch == 0:
            a,c = 1+l//2+r//2,1
        elif mismatch == 1:
            a,c = (l+1)//2+(r+1)//2,int(l>0)+int(r>0)-1
        else:
            raise ValueError("single exceptional letter gives mismatch count 0 or 1")
        return min(self.length+self.uniform,a+2*self.uniform), min(2*self.length+1,2*self.uniform+c)

    def count_bounds(self, mismatch, diagonal):
        lo,hi = self.diagonals(mismatch)
        if not lo <= diagonal <= hi:
            raise ValueError("diagonal count infeasible for this mismatch layer")
        lower = int(diagonal<self.length)+int(diagonal<self.uniform)
        lower += int(mismatch == 1 and diagonal < self.lower_break)
        a,c = self.upper_lines(mismatch)
        upper = min(a-2*diagonal,c-diagonal)
        return lower,upper

    def slice(self, mismatch):
        lo,hi = self.diagonals(mismatch)
        candidates = {(d,g) for d in (lo,hi) for g in self.count_bounds(mismatch,d)}
        a,c = self.upper_lines(mismatch)
        kink = a-c
        if lo < kink < hi:
            candidates.add((kink,self.count_bounds(mismatch,kink)[1]))
        cut = self.lower_break
        if mismatch == 1 and lo < cut < hi:
            candidates.add((cut,self.count_bounds(mismatch,cut)[0]))
        return polygon(candidates)

    def point(self, mismatch, diagonal, gaps):
        return mismatch,self.length+self.uniform-2*diagonal,gaps

    def facet(self, u, v, w, bound):
        # Transform u*x+v*d+w*g <= bound from diagonals to spaces.
        coefficients = (2*u,-v,2*w,2*bound-v*(self.length+self.uniform))
        scale = gcd(*coefficients)
        return tuple(x//scale for x in coefficients)

    def face_list(self):
        a,b = self.slice(0),self.slice(1)
        unique_edges = [subtract(p,ring[0]) for ring in (a,b) for p in ring[1:]]
        span = 1 + bool(unique_edges) + any(
            determinant(e,f) for e,f in combinations(unique_edges,2)
        )
        if span == 3:
            directions = normals(a) | normals(b)
        elif span == 2:
            direction = primitive(unique_edges[0])
            directions = {direction,tuple(-x for x in direction)}
        else:
            directions = set()
        facets = []
        if dimension(a) == span-1:
            facets.append(self.facet(-1,0,0,0))
        if dimension(b) == span-1:
            facets.append(self.facet(1,0,0,1))
        for direction in sorted(directions):
            amax = max(dot(direction,p) for p in a)
            bmax = max(dot(direction,p) for p in b)
            facets.append(self.facet(amax-bmax,*direction,amax))
        vertices = [self.point(x,d,g) for x,ring in enumerate((a,b)) for d,g in ring]
        return {"dimension":span,"vertices":vertices,"facets":facets}


def dimension(corners):
    return min(2,len(corners)-1)


def normals(corners):
    if len(corners) <= 1:
        return set()
    return {primitive((q[1]-p[1],p[0]-q[0]))
            for p,q in zip(corners,corners[1:]+corners[:1])}


def from_sequences(first, second):
    if not second or any(c != second[0] for c in second):
        raise ValueError("second row must be a nonempty uniform sequence")
    positions = [i+1 for i,c in enumerate(first) if c != second[0]]
    if len(positions) != 1:
        raise ValueError("first row must have exactly one exceptional letter")
    return Instance(len(first),len(second),positions[0])
