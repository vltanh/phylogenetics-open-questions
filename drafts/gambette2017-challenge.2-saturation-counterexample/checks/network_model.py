import networkx as nx
from functools import lru_cache
from itertools import combinations

def trees(X):
    X=tuple(sorted(X))
    if len(X)==1:return [X[0]]
    out=[]
    for size in range(1,len(X)):
        for A in combinations(X[1:],size-1):
            A=tuple(sorted((X[0],)+A))
            B=tuple(x for x in X if x not in A)
            if not B:continue
            for l in trees(A):
                for r in trees(B):out.append((l,r))
    return out

def tree_graph(t,n):
    g=nx.DiGraph();nextid=n
    def rec(x):
        nonlocal nextid
        if isinstance(x,int):g.add_node(x,kind='leaf',label=x);return x
        a=rec(x[0]);b=rec(x[1]);v=nextid;nextid+=1;g.add_node(v,kind='tree');g.add_edge(v,a);g.add_edge(v,b);return v
    root=rec(t);g.nodes[root]['kind']='root';return g

def add_retic(G,e,f):
    g=G.copy();u,v=e;p,q=f
    if e==f:return None
    fresh=max(g.nodes)+1
    s=fresh;t=fresh+1
    g.remove_edge(u,v);g.remove_edge(p,q)
    g.add_node(s,kind='tree');g.add_node(t,kind='retic')
    g.add_edges_from([(u,s),(s,v),(p,t),(t,q),(s,t)])
    if not nx.is_directed_acyclic_graph(g):return None
    if any(g.in_degree(i)!=0 and g.in_degree(i)!=1 for i in g.nodes if g.nodes[i]['kind']!='retic'):return None
    if any(g.in_degree(i)!=2 or g.out_degree(i)!=1 for i in g.nodes if g.nodes[i]['kind']=='retic'):return None
    if any(g.out_degree(i)!=2 for i in g.nodes if g.nodes[i]['kind'] in ('tree','root')):return None
    if not is_level1(g):return None
    return g

def is_level1(g):
    und=g.to_undirected()
    for comp in nx.biconnected_components(und):
        if len(comp)<3:continue
        sub=und.subgraph(comp)
        if sub.number_of_edges()<len(comp):continue
        if len(comp)<4:return False
        if sum(g.nodes[v]['kind']=='retic' for v in comp)!=1:return False
    return True

def rset(g,n):
    ret=[v for v in g.nodes if g.nodes[v]['kind']=='retic']
    root=next(v for v in g if g.nodes[v]['kind']=='root')
    result=set()
    from itertools import product
    for take in product((0,1),repeat=len(ret)):
        h=g.copy()
        for v,k in zip(ret,take):
            ps=sorted(h.predecessors(v))
            h.remove_edge(ps[1-k],v)
        if any(h.in_degree(v)!=1 for v in h if v!=root):raise ValueError('not tree')
        parent={v:next(h.predecessors(v)) for v in h if v!=root}
        ancestors={}
        for x in range(n):
            p=x;seq=[]
            while p!=root:seq.append(p);p=parent[p]
            seq.append(root)
            ancestors[x]=seq
        depth={root:0}
        for v in nx.topological_sort(h):
            if v!=root:depth[v]=depth[parent[v]]+1
        def lca(a,b):
            both=set(ancestors[a])&set(ancestors[b])
            return max(depth[x] for x in both)
        for a,b,c in combinations(range(n),3):
            x,y,z=lca(a,b),lca(a,c),lca(b,c)
            if x>max(y,z):result.add((a,b,c)) # ab|c
            if y>max(x,z):result.add((a,c,b)) # ac|b
            if z>max(x,y):result.add((b,c,a)) # bc|a
    return frozenset(result)

def N0():
    g=nx.DiGraph()
    # leaves 0..4, cherry (0,1), singleton c=2 under c, b=3 under b, retic child=4
    for i in range(5):g.add_node(i,kind='leaf',label=i)
    for v,k in [(5,'root'),(6,'tree'),(7,'tree'),(8,'tree'),(9,'retic'),(10,'tree')]:g.add_node(v,kind=k)
    g.add_edges_from([(5,6),(5,7),(6,8),(6,10),(8,9),(8,2),(7,9),(7,3),(9,4),(10,0),(10,1)])
    return g

def iso(g,h):
    return nx.is_isomorphic(g,h,node_match=lambda a,b: (a['kind']==b['kind'] and (a['label']==b['label'] if a['kind']=='leaf' else True)))

if __name__=='__main__':
    n=5;base=N0();assert is_level1(base);Rb=rset(base,n);print('N0',len(Rb),sorted(Rb))
    allT=trees(range(n));print('trees',len(allT));nt=0; nr=0; compatible=0; noniso=0
    for t in allT:
        T=tree_graph(t,n);rt=rset(T,n)
        nt+=1
        if Rb<=rt:
            print('TREE COUNTEREXAMPLE!',t)
            break
        for e in list(T.edges):
            for f in list(T.edges):
                z=add_retic(T,e,f)
                if z is None:continue
                nr+=1
                if Rb<=rset(z,n):
                    compatible+=1
                    if not iso(base,z):
                        noniso+=1
                        print('noniso compatible 1-retic!',t,e,f,sorted(z.edges))
                        raise SystemExit(3)
    print('done checked tree',nt,'one retic',nr,'compatible',compatible,'noniso',noniso)
