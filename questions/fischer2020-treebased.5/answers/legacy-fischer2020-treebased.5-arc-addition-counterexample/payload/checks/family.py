"""Exact arc-addition counterexample family; all indices are zero based."""
from itertools import product
class DiGraph:
    def __init__(self,edges=()):
        self.edges=set(edges)
    def __iter__(self):
        return iter({v for e in self.edges for v in e})
    def __len__(self):
        return len(set(self))
    def add_edges_from(self,edges): self.edges.update(edges)
    def add_edge(self,u,v): self.edges.add((u,v))
    def remove_edges_from(self,edges):
        for e in edges: self.edges.remove(e)
    def in_degree(self,v): return sum(b==v for a,b in self.edges)
    def out_degree(self,v): return sum(a==v for a,b in self.edges)

def closure(G):
    adj={v:[] for v in G}
    for u,v in G.edges: adj[u].append(v)
    out=set()
    for v in G:
        stack=list(adj[v]); seen=set()
        while stack:
            w=stack.pop()
            if w in seen: continue
            seen.add(w);out.add((v,w));stack.extend(adj[w])
    return DiGraph(out)

def is_dag(G): return all(u!=v for u,v in closure(G).edges)
def is_tree(G):
    return is_dag(G) and sum(G.in_degree(v)==0 for v in G)==1 and all(G.in_degree(v)<=1 for v in G)


def family(m, n=1):
    assert m >= 1 and n >= 1
    w=n+1
    G=DiGraph()
    G.add_edges_from(("root", ("T",0,j)) for j in range(w))
    for i in range(m):
        G.add_edges_from((("T",i,j),("R",i,k)) for j in range(w) for k in range(w))
        if i+1<m:
            G.add_edges_from((("R",i,j),("T",i+1,j)) for j in range(w))
    for j in range(n-1): G.add_edge(("R",m-1,j),("X",j))
    G.add_edges_from([(("R",m-1,n-1),"z"),(("R",m-1,n),"z"),("z",("X",n-1))])
    return G

def witness_tree(m,n=1):
    w=n+1
    T=DiGraph()
    T.add_edges_from(("root",("T",0,j)) for j in range(w))
    for i in range(m):
        T.add_edges_from((("T",i,j),("R",i,j)) for j in range(w))
        if i+1<m: T.add_edges_from((("R",i,j),("T",i+1,j)) for j in range(w))
    for j in range(n-1): T.add_edge(("R",m-1,j),("X",j))
    T.add_edges_from([(("R",m-1,n-1),"z"),("z",("X",n-1))])
    return T

def augment(m,n=1):
    G=family(m,n); a,b=n-1,n
    additions=[((("T",0,a),("R",0,b)),("root",("T",0,b)))]
    additions += [((("T",i,a),("R",i,b)),(("T",i-1,b),("R",i-1,b))) for i in range(1,m)]
    additions += [((("R",m-1,a),"z"),(("T",m-1,b),("R",m-1,b)))]
    for i,((u,v),(p,q)) in enumerate(additions):
        s,h=("S",i),("H",i)
        G.remove_edges_from([(u,v),(p,q)])
        G.add_edges_from([(u,s),(s,v),(p,h),(h,q),(s,h)])
        assert is_dag(G)
    P=["root",("T",0,a),("S",0),("H",0),("T",0,b)]
    for i in range(m-1):
        P.extend([("R",i,a),("T",i+1,a),("S",i+1),("H",i+1),("R",i,b),("T",i+1,b)])
    P.extend([("R",m-1,a),("S",m),("H",m),("R",m-1,b),"z",("X",n-1)])
    T=DiGraph(zip(P,P[1:]))
    for j in range(n-1):
        Q=["root"]
        for i in range(m): Q.extend([("T",i,j),("R",i,j)])
        Q.append(("X",j)); T.add_edges_from(zip(Q,Q[1:]))
    return G,T,additions

def ordered_antichains(m,n=1):
    return [[("T",i,j) for j in range(n+1)] for i in range(m)]+[[('R',m-1,j) for j in range(n+1)]]

def check(m,n):
    G=family(m,n); T=witness_tree(m,n); A,S,adds=augment(m,n)
    assert is_dag(G)
    assert is_tree(T) and set(T)==set(G)
    assert all(e in G.edges for e in T.edges)
    assert len([u for u in T if T.out_degree(u)==0])==n+1
    for H in [G,A]:
        assert is_dag(H)
        assert {v for v in H if H.in_degree(v)==0}=={'root'}
        assert {v for v in H if H.out_degree(v)==0}=={('X',j) for j in range(n)}
        for v in H:
            d,e=H.in_degree(v),H.out_degree(v)
            assert (v=='root' and d==0 and e>=2) or (d==1 and e==0) or (d==1 and e>=2) or (d>=2 and e==1), (v,d,e)
            if n==1: assert (d,e) in {(0,2),(1,0),(1,2),(2,1)}
    assert is_tree(S) and set(S)==set(A)
    assert all(e in A.edges for e in S.edges)
    assert len([u for u in S if S.out_degree(u)==0])==n
    reach=closure(G)
    antichains=ordered_antichains(m,n)
    for X in antichains:
        assert len(X)==n+1
        assert all((x,y) not in reach.edges for x,y in product(X,repeat=2) if x!=y)
    for i,X in enumerate(antichains):
        for Y in antichains[i+1:]:
            assert all((x,y) in reach.edges for x,y in product(X,Y))
    assert len(adds)==m+1
    return len(G),len(G.edges),len(A),len(S.edges)

if __name__=='__main__':
    count=0
    for n in range(1,7):
        for m in range(1,21): check(m,n);count+=1
    print(f'PASS {count} families; binary and nonbinary degree constraints, witnesses and ordered-antichain certificates')
    print('small binary counterexample m=2 n=1:',check(2,1))
