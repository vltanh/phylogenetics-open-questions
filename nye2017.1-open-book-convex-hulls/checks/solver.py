"""Exact rational open-book hull and projection certificates.

The reference active-face enumeration is exponential in dimension. The hull
formula also allows conventional convex quadratic programming, followed by the
same exact certificate check. No floating point is used here.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations


def vec(v):
    return tuple(F(x) for x in v)


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def mul(c, a):
    return tuple(c * x for x in a)


def dot(a, b):
    return sum((x * y for x, y in zip(a, b)), F(0))


def distance2(a, b):
    return dot(sub(a, b), sub(a, b))


@dataclass(frozen=True)
class Point:
    page: int
    x: tuple
    r: F

    def __post_init__(self):
        object.__setattr__(self, "x", vec(self.x))
        object.__setattr__(self, "r", F(self.r))
        if self.r < 0:
            raise ValueError("The radial coordinate must be nonnegative")

    @property
    def chart(self):
        return self.x + (self.r,)


def crossing(p, q):
    if p.page == q.page or p.r <= 0 or q.r <= 0:
        raise ValueError("A crossing uses positive radii on different pages")
    return tuple((q.r*x+p.r*y)/(p.r+q.r) for x, y in zip(p.x, q.x))


def spine_generators(points):
    out = {p.x for p in points if p.r == 0}
    out.update(crossing(p,q) for p,q in combinations(points,2)
               if p.page != q.page and p.r > 0 and q.r > 0)
    return sorted(out)


def page_generators(points, pages):
    points, pages = tuple(points), tuple(pages)
    if points and len({len(p.x) for p in points}) != 1:
        raise ValueError("Inconsistent spine dimensions")
    if any(p.page not in pages for p in points):
        raise ValueError("An input page is missing")
    common = {x+(F(0),) for x in spine_generators(points)}
    return {j: sorted(common | {p.chart for p in points if p.page == j}) for j in pages}


def solve_linear(A,b):
    n = len(b)
    M = [list(map(F,row))+[F(rhs)] for row,rhs in zip(A,b)]
    for col in range(n):
        pivot = next((i for i in range(col,n) if M[i][col]),None)
        if pivot is None:
            return None
        M[col],M[pivot] = M[pivot],M[col]
        scale = M[col][col]
        M[col] = [x/scale for x in M[col]]
        for i in range(n):
            if i != col:
                scale = M[i][col]
                M[i] = [a-scale*b for a,b in zip(M[i],M[col])]
    return tuple(row[-1] for row in M)


def rank(rows):
    if not rows:
        return 0
    M = [list(map(F,row)) for row in rows]
    i = 0
    for j in range(len(M[0])):
        pivot = next((p for p in range(i,len(M)) if M[p][j]),None)
        if pivot is None:
            continue
        M[i],M[pivot] = M[pivot],M[i]
        scale = M[i][j]
        M[i] = [x/scale for x in M[i]]
        for p in range(len(M)):
            if p != i:
                scale = M[p][j]
                M[p] = [a-scale*b for a,b in zip(M[p],M[i])]
        i += 1
        if i == len(M):
            break
    return i


def affine_rank(points):
    return -1 if not points else rank([sub(x,points[0]) for x in points[1:]])


def verify_certificate(vertices,target,cert):
    if not vertices or len(cert["weights"]) != len(vertices):
        return False
    weights,y = tuple(map(F,cert["weights"])),vec(cert["point"])
    if len(y) != len(target) or any(w<0 for w in weights) or sum(weights) != 1:
        return False
    if any(len(v) != len(y) for v in vertices):
        return False
    if "squared_distance" in cert and F(cert["squared_distance"]) != distance2(y,target):
        return False
    represented = tuple(sum((weights[i]*vertices[i][j] for i in range(len(vertices))),F(0))
                        for j in range(len(y)))
    return represented == y and all(dot(sub(y,target),sub(v,y)) >= 0 for v in vertices)


def project_polytope(vertices,target):
    vertices,target = tuple(map(vec,vertices)),vec(target)
    if not vertices:
        return None
    if any(len(v) != len(target) for v in vertices):
        raise ValueError("Inconsistent dimensions")
    for count in range(1,min(len(vertices),len(target)+1)+1):
        for active in combinations(range(len(vertices)),count):
            base = vertices[active[0]]
            D = [sub(vertices[i],base) for i in active[1:]]
            coeff = solve_linear([[dot(a,b) for b in D] for a in D],
                                 [dot(a,sub(target,base)) for a in D])
            if coeff is None:
                continue
            bary = (1-sum(coeff),)+coeff
            if min(bary) < 0:
                continue
            y = tuple(sum((bary[j]*vertices[active[j]][i] for j in range(count)),F(0))
                      for i in range(len(target)))
            weights = [F(0)]*len(vertices)
            for i,w in zip(active,bary):
                weights[i] = w
            cert = {"point":y,"weights":weights}
            if verify_certificate(vertices,target,cert):
                cert["squared_distance"] = distance2(y,target)
                return cert
    raise ArithmeticError("No active-set certificate found")


def project_book(points,pages,target):
    generators = page_generators(points,pages)
    certs = {}
    for j,vertices in generators.items():
        folded = target.x+(target.r if j == target.page else -target.r,)
        cert = project_polytope(vertices,folded)
        if cert is not None:
            certs[j] = cert
    if not certs:
        return None
    best = min(certs,key=lambda j:(certs[j]["squared_distance"],j))
    return {"best_page":best,"point":certs[best]["point"],
            "squared_distance":certs[best]["squared_distance"],"page_certificates":certs}
