"""Exact Smith–Waterman score envelope in a rational 3D box.

A score plane is (raw, slope_offset, slope_open, slope_extension), with all
three slopes nonpositive. The substitution table is integral. Box endpoints
are integers or Fraction values.
"""
from fractions import Fraction
from itertools import combinations
from math import lcm


def value(plane, point):
    return plane[0] + sum(x*s for x, s in zip(point, plane[1:]))


def scaled(vector):
    denominator = lcm(*(Fraction(x).denominator for x in vector))
    return denominator, tuple(int(x*denominator) for x in vector)


def local_oracle(x, y, matrix, point, center, transform=lambda s:s):
    """Choose the first robust scoring plane under an inward lexicographic tilt."""
    den, (a,b,c) = scaled(point)
    _, (u,v,w) = scaled(tuple(m-p for m,p in zip(center,point)))
    def key(s):
        raw, i,j,k = transform(s)
        return (raw*den+a*i+b*j+c*k, u*i+v*j+w*k,i,j,k)
    def shifted(s,raw=0,pair=0,opened=0,extension=0):
        return (s[0]+raw,s[1]-pair,s[2]-opened,s[3]-extension)
    zero = (0,0,0,0)
    best = zero
    prev = [None]*(len(y)+1)
    for i in range(len(x)+1):
        row = [None]*(len(y)+1)
        for j in range(len(y)+1):
            match = zero
            if i and j:
                old = max((s for s in prev[j-1] if s is not None), key=key)
                match = max(zero,shifted(old,raw=matrix[x[i-1],y[j-1]],pair=1),key=key)
            ins = None if not i else max((shifted(s,opened=(t!=1),extension=1)
                    for t,s in enumerate(prev[j]) if s is not None),key=key)
            delete = None if not j else max((shifted(s,opened=(t!=2),extension=1)
                    for t,s in enumerate(row[j-1]) if s is not None),key=key)
            row[j] = (match,ins,delete)
            best = max(best,*(s for s in row[j] if s is not None),key=key)
        prev = row
    return best


def box_constraints(box):
    constraints=[]
    for axis,(low,high) in enumerate(box):
        if low>=high:
            raise ValueError('each box interval must have positive width')
        for side,endpoint in ((1,low),(-1,high)):
            normal=[0,0,0]
            normal[axis]=side
            constraints.append((*normal,-side*endpoint))
    return constraints


def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def vertices(inequalities):
    """Vertices of a bounded cell given by n·p + offset >= 0, in R³."""
    points=set()
    rows=[scaled(q)[1] for q in inequalities]
    for a,b,c in combinations(rows,3):
        bc,ca,ab=cross(b,c),cross(c,a),cross(a,b)
        det=dot(a[:3],bc)
        if not det:
            continue
        nums=tuple(-a[3]*bc[j]-b[3]*ca[j]-c[3]*ab[j] for j in range(3))
        if det<0:
            nums,det=tuple(-n for n in nums),-det
        if all(dot(q[:3],nums)+q[3]*det>=0 for q in rows):
            points.add(tuple(Fraction(n,det) for n in nums))
    return points


def cell_constraints(plane,planes,domain):
    hs=list(domain)
    for other in planes:
        if plane!=other:
            hs.append(tuple(plane[j]-other[j] for j in (1,2,3,0)))
    return hs


def certify_polytope(x,y,matrix,domain,center,transform=lambda s:s):
    """domain is a bounded, full-dimensional rational H-polytope; center is interior."""
    def solve(p):
        return transform(local_oracle(x,y,matrix,p,center,transform))
    planes=[solve(center)]
    certified=set()
    calls=1
    while True:
        cells={s:vertices(cell_constraints(s,planes,domain)) for s in planes}
        candidates=sorted(set().union(*cells.values())-certified)
        for q in candidates:
            actual=solve(q)
            calls+=1
            if value(actual,q)>max(value(f,q) for f in planes):
                planes.append(actual)
                break
            certified.add(q)
        else:
            return cells,calls


def certify(x,y,matrix,box):
    box=tuple(tuple(map(Fraction,interval)) for interval in box)
    return certify_polytope(x,y,matrix,box_constraints(box),tuple((a+b)/2 for a,b in box))


SIMPLEX=((1,0,0,0),(0,1,0,0),(0,0,1,0),(-1,-1,-1,1))


def signed_chart(plane,signs):
    base=plane[0]
    return (base,*(s*a-base for a,s in zip(plane[1:],signs)))


def certify_octant(x,y,matrix,signs=(1,1,1)):
    if len(signs)!=3 or any(s not in (-1,1) for s in signs):
        raise ValueError('three signs are required')
    return certify_polytope(x,y,matrix,SIMPLEX,(Fraction(1,4),)*3,
                            lambda s: signed_chart(s,signs))


def face_points(cells,domain):
    """One exact relative-interior sample for every closed subdivision face."""
    faces=set()
    for plane,vs in cells.items():
        initial=frozenset(vs)
        pending=[initial]
        while pending:
            face=pending.pop()
            if face in faces:
                continue
            faces.add(face)
            for row in cell_constraints(plane,cells,domain):
                restricted=frozenset(p for p in face if dot(row[:3],p)+row[3]==0)
                if restricted and restricted!=face:
                    pending.append(restricted)
    return {face:tuple(sum(p[i] for p in face)/len(face) for i in range(3))
            for face in faces}


def traceback(x,y,matrix,point):
    """Return optimal endpoints and only predecessors reachable from them.

    State 0 is a charged diagonal or a fresh local start, state 1 a gap in the
    second word, state 2 a gap in the first. A None predecessor is a fresh
    alignment at the current coordinate.
    """
    den,(a,b,c)=scaled(point)
    scores={}
    backs={}
    for i in range(len(x)+1):
        for j in range(len(y)+1):
            for state in range(3):
                node=(i,j,state)
                options=[]
                if state==0:
                    options.append((0,None))
                    di,dj=i-1,j-1
                elif state==1:
                    di,dj=i-1,j
                else:
                    di,dj=i,j-1
                if di>=0 and dj>=0:
                    for prev in range(3):
                        old=(di,dj,prev)
                        if old not in scores:
                            continue
                        step=(den*matrix[x[i-1],y[j-1]]-a if state==0
                              else -c-b*int(prev!=state))
                        options.append((scores[old]+step,old))
                if options:
                    scores[node]=max(s for s,_ in options)
                    backs[node]=tuple(q for s,q in options if s==scores[node])
    opt=max(scores.values())
    ends=tuple(q for q,v in scores.items() if v==opt)
    reachable={}
    todo=list(ends)
    while todo:
        node=todo.pop()
        if node not in reachable:
            reachable[node]=backs[node]
            todo.extend(p for p in backs[node] if p is not None)
    return Fraction(opt,den),ends,reachable
