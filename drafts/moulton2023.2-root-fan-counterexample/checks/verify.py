"""Verify root-fan examples by rotation enumeration and an independent planarity test."""
from collections import defaultdict
from itertools import combinations, permutations, product
import networkx as nx

def theta(kind):
    arcs = [('r','p'),('r','q'),('p','u'),('p','t'),('u','q'),('u','x'),('q','t'),('t','y')]
    def decorate(a,b,v,z):
        arcs.remove((a,b))
        arcs.extend([(a,v),(v,b),(v,z)])
    if kind>=3:
        decorate('q','t','s','z')
    if kind==5:
        decorate('r','q','w','h')
        decorate('p','t','v','j')
    return nx.DiGraph(arcs)

def wheel(d):
    arcs = []
    for i in range(d):
        r,u,m,x = 'r',('u',i),('m',i),('x',i)
        arcs.extend([(r,u),(u,m),(('u',(i+1)%d),m),(m,x)])
    return nx.DiGraph(arcs)

def check(G,root='r'):
    leaves = {u for u in G if not G.out_degree(u)}
    assert nx.is_directed_acyclic_graph(G)
    assert all((G.in_degree(u)==0)==(u==root) for u in G)
    raw = G.to_undirected()
    fan = raw.copy()
    fan.add_edges_from((root,x) for x in leaves)
    apex = raw.copy()
    apex.add_edges_from(('apex',x) for x in leaves|{root})
    planar,rotation = nx.check_planarity(fan)
    assert planar and not nx.check_planarity(apex)[0]
    rotation.check_structure()
    return leaves

def face_sets(raw):
    vertices = list(raw)
    choices = []
    for v in vertices:
        neighbors = list(raw[v])
        choices.append([(neighbors[0],)+part for part in permutations(neighbors[1:])])
    for chosen in product(*choices):
        succ = {v:{u:row[(i+1)%len(row)] for i,u in enumerate(row)}
                for v,row in zip(vertices,chosen)}
        darts = {(v,u) for v in raw for u in raw[v]}
        faces = []
        while darts:
            v,u = next(iter(darts))
            face = set()
            while (v,u) in darts:
                darts.remove((v,u))
                face.add(v)
                v,u = u,succ[u][v]
            faces.append(face)
        if len(raw)-raw.number_of_edges()+len(faces)==2:
            yield faces

def min_cover(G,leaves):
    cost = len(leaves)+1
    embeddings = 0
    for faces in face_sets(G.to_undirected()):
        embeddings += 1
        root_faces = [face for face in faces if 'r' in face]
        for k in range(1,min(cost,len(root_faces)+1)):
            if any(leaves <= set.union(*fs) for fs in combinations(root_faces,k)):
                cost = k
                break
    assert embeddings
    return cost,embeddings

def normal_temporal(G):
    for a,b in G.edges:
        H = G.copy()
        H.remove_edge(a,b)
        assert not nx.has_path(H,a,b)
    times = {'r':0,'p':1,'u':2,'w':2,'q':2,'s':3,'v':3,'t':3,
             'x':4,'y':4,'z':4,'h':4,'j':4}
    assert all(times[a]==times[b] if G.in_degree(b)==2 else times[a]<times[b] for a,b in G.edges)

def run():
    for n in (2,3,5):
        G = theta(n)
        leaves = check(G)
        assert len(leaves)==n
        assert all((G.in_degree(v),G.out_degree(v)) in {(0,2),(1,2),(2,1),(1,0)} for v in G)
        if n>=3:
            assert all(v in leaves or any(G.in_degree(w)==1 for w in G[v]) for v in G)
        if n==5:
            normal_temporal(G)
        cost,count = min_cover(G,leaves)
        assert cost==2
        print(f"{n} leaves: {count} spherical rotations; optimum {cost} faces")
    for n in range(3,65):
        G=wheel(n)
        leaves=check(G)
        if n<=5:
            assert min_cover(G,leaves)[0]==n
    print("wheel augmentations 3..64, exhaustive original rotations through degree 5")

if __name__=='__main__':
    run()
