"""Independent exhaustive check of the eleven-vertex binary counterexample."""
from family import family
from collections import deque

def topo_hamiltonian(vcount,edges):
    out=[[] for _ in range(vcount)];deg=[0]*vcount
    for u,v in edges: out[u].append(v);deg[v]+=1
    todo=deque(i for i in range(vcount) if deg[i]==0)
    dp=[1]*vcount;count=0
    while todo:
        u=todo.popleft();count+=1
        for v in out[u]:
            dp[v]=max(dp[v],dp[u]+1);deg[v]-=1
            if deg[v]==0:todo.append(v)
    return count==vcount, max(dp)==vcount if count==vcount else False

def add(edges,source,target,nextid):
    u,v=source;p,q=target;s,t=nextid,nextid+1
    return (edges-{source,target})|{(u,s),(s,v),(p,t),(t,q),(s,t)}

def run(m,budget):
    G=family(m,1);vertices=list(G);idx={v:i for i,v in enumerate(vertices)}
    E={(idx[u],idx[v]) for u,v in G.edges};V=len(vertices)
    counts=[0]*(budget+1);counts[0]=1;found=[0]*(budget+1)
    def visit(edges,n,k):
        if k==budget:return
        for a in edges:
            for b in edges:
                if a==b:continue
                F=add(edges,a,b,n)
                dag,ham=topo_hamiltonian(n+2,F)
                if not dag:continue
                counts[k+1]+=1;found[k+1]+=ham
                visit(F,n+2,k+1)
    visit(E,V,0)
    return {'m':m,'vertices':V,'arcs':len(E),'budget':budget,'legal_sequences_by_length':counts,'tree_based_sequences_by_length':found}

if __name__=='__main__':
    print(run(1,1))
    print(run(2,2))
