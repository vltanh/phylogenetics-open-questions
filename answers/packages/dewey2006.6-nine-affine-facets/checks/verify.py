"""Independent affine-grid and facet checks for the one-exception family."""

from collections import defaultdict
from itertools import combinations, product
from random import Random

from facets import Instance, from_sequences
from witness import max_word, min_word, summarize, vertex_word


def literal_summaries(instance):
    m,n,t = instance.length,instance.uniform,instance.marked
    grid = [[defaultdict(set) for _ in range(n+1)] for _ in range(m+1)]
    grid[0][0]["D"].add((0,0,0))
    for i,j in product(range(m+1),range(n+1)):
        for previous,states in grid[i][j].items():
            for x,s,g in states:
                if i<m and j<n:
                    grid[i+1][j+1]["D"].add((x+int(i+1==t),s,g))
                if i<m:
                    grid[i+1][j]["H"].add((x,s+1,g+int(previous!="H")))
                if j<n:
                    grid[i][j+1]["V"].add((x,s+1,g+int(previous!="V")))
    return set().union(*grid[-1][-1].values())


def diff(a,b):
    return tuple(x-y for x,y in zip(a,b))


def cross(a,b):
    u,v,w = a
    x,y,z = b
    return (v*z-w*y,w*x-u*z,u*y-v*x)


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def affine_dimension(points):
    points = list(points)
    if len(points)<=1:
        return len(points)-1
    origin,*others = points
    differences = [diff(p,origin) for p in others]
    u = differences[0]
    norm = next((cross(u,v) for v in differences if any(cross(u,v))),None)
    if norm is None:
        return 1
    return 3 if any(dot(norm,v) for v in differences) else 2


def strict_corners(points):
    # A 2D segment's endpoints, or the endpoints of every supporting side line.
    points = sorted(set(points))
    if len(points)<=1:
        return set(points)
    corners = set()
    for a,b in combinations(points,2):
        dx,dy = diff(b,a)
        offsets = [(dx*(y-a[1])-dy*(x-a[0]),(x,y)) for x,y in points]
        if all(offset>=0 for offset,_ in offsets) or all(offset<=0 for offset,_ in offsets):
            face = [point for offset,point in offsets if not offset]
            corners.update((min(face),max(face)))
    return corners


def exposed_facets(points, corners, dimension):
    # Enumerate candidate supporting planes in 3D from affinely independent triples.
    # For intrinsic dimension two, candidate edge lines give projected normals.
    if dimension==1:
        return {frozenset([x]) for x in corners}
    if dimension==2:
        basis = next(cross(diff(q,p),diff(r,p)) for p,q,r in combinations(corners,3)
                     if any(cross(diff(q,p),diff(r,p))))
        normals = [cross(basis,diff(q,p)) for p,q in combinations(corners,2)]
        wanted = 1
    else:
        normals = [cross(diff(q,p),diff(r,p)) for p,q,r in combinations(corners,3)]
        wanted = 2
    facets = set()
    for normal in normals:
        if not any(normal):
            continue
        values = [(dot(normal,p),p) for p in points]
        for side in (min,max):
            extreme = side(v for v,_ in values)
            face = frozenset(p for v,p in values if v==extreme)
            if affine_dimension(face)==wanted:
                facets.add(face)
    return facets


def verify_instance(instance):
    points = literal_summaries(instance)
    hull = instance.face_list()
    dimension = affine_dimension(points)
    assert hull["dimension"] == dimension
    corners = set()
    count_tabs = defaultdict(set)
    for mismatch,spaces,gaps in points:
        diagonal = (instance.length+instance.uniform-spaces)//2
        count_tabs[mismatch,diagonal].add(gaps)
    expected = {(x,d) for x in (0,1) for d in range(instance.diagonals(x)[0],instance.diagonals(x)[1]+1)}
    assert set(count_tabs) == expected
    for x,diag in count_tabs:
        lower,upper=instance.count_bounds(x,diag)
        assert (lower,upper)==(min(count_tabs[x,diag]),max(count_tabs[x,diag]))
        assert summarize(instance,min_word(instance,x,diag))==(x,diag,lower)
        assert summarize(instance,max_word(instance,x,diag))==(x,diag,upper)
    for x in (0,1):
        corners.update((x,s,g) for s,g in strict_corners((s,g) for y,s,g in points if y==x))
    assert set(hull["vertices"])==corners
    candidates = set()
    for a,b,c,bound in hull["facets"]:
        face = frozenset(p for p in points if dot((a,b,c),p)==bound)
        assert all(dot((a,b,c),p)<=bound for p in points)
        assert affine_dimension(face)==dimension-1
        candidates.add(face)
    assert len(candidates)==len(hull["facets"])
    assert candidates==exposed_facets(points,corners,dimension)
    assert len(corners)<=11 and len(candidates)<=9


def verify_sharp_family():
    for m in range(4,101):
        instance = Instance(m,m+3,2)
        hull = instance.face_list()
        named = {
            instance.facet(-1,0,0,0),instance.facet(1,0,0,1),
            instance.facet(1,-1,0,0),instance.facet(-1,1,0,m-1),
            instance.facet(0,1,1,2*m+1),instance.facet(0,2,1,2*m+3),
            instance.facet(-1,0,-1,-2),instance.facet(2,-1,-1,-2),
            instance.facet(2,-1,2-m,4-2*m)
        }
        assert set(hull["facets"])==named and len(hull["vertices"])==11
        for p in hull["vertices"]:
            x,d,g = summarize(instance,vertex_word(instance,p))
            assert instance.point(x,d,g)==p


if __name__=="__main__":
    small = [Instance(m,n,t) for m,n in product(range(1,9),repeat=2) for t in range(1,m+1)]
    rng = Random(715)
    extra = [Instance(m,n,rng.randrange(1,m+1))
             for m,n in ((rng.randrange(3,16),rng.randrange(3,16)) for _ in range(150))]
    for specimen in (*small,*extra):
        verify_instance(specimen)
    verify_sharp_family()
    assert from_sequences("ABAA","AAAAAAA")==Instance(4,7,2)
    print(f"{len(small)+len(extra)} exact native hulls, reachable extrema, and complete relative facet lists checked.")
    print("97 sharp-family instances have 11 vertices and nine facets with literal witnesses.")
