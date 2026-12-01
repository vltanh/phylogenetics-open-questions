"""LP-free target projection bounds; arithmetic is exact on rational inputs."""
from fractions import Fraction as F

def key(i,j): return (i,j) if i<j else (j,i)

def best_assignment(matrix):
    """Hungarian shortest-augmenting-path algorithm on a square maximum-weight matrix."""
    n=len(matrix)
    if not n: return []
    price_left=[0]*(n+1);price_right=[0]*(n+1)
    assigned=[0]*(n+1);source=[0]*(n+1)
    for row in range(1,n+1):
        assigned[0]=row;col=0
        slack=[None]*(n+1);seen=[False]*(n+1)
        while True:
            seen[col]=True;i=assigned[col];best=None
            for j in range(1,n+1):
                if seen[j]:continue
                rc=-matrix[i-1][j-1]-price_left[i]-price_right[j]
                if slack[j] is None or rc<slack[j]:
                    slack[j]=rc;source[j]=col
                if best is None or slack[j]<slack[best]:best=j
            delta=slack[best]
            for j in range(n+1):
                if seen[j]:
                    price_left[assigned[j]]+=delta;price_right[j]-=delta
                else:
                    slack[j]-=delta
            col=best
            if assigned[col]==0:break
        while col:
            prev=source[col];assigned[col]=assigned[prev];col=prev
    return [(assigned[j]-1,j-1) for j in range(1,n+1)]

def star_at(n,c,target,U,r):
    clones=[i for i in range(n) for _ in range(int(2*(1-r*(i in target))))]
    allowed=lambda i,j: i!=j and key(i,j)!=target
    matrix=[[c[key(i,j)] if allowed(i,j) else 0 for j in clones] for i in clones]
    x={e:F(0) for e in c};x[target]=r
    for left,right in best_assignment(matrix):
        i,j=clones[left],clones[right]
        if allowed(i,j):x[key(i,j)]+=F(1,4)
    for i in range(n):assert sum(z for e,z in x.items() if i in e)<=1
    return (U-sum(x[e]*c[e] for e in x if e!=target))/r,x

def star(n,c,target,U):
    target=key(*target)
    return min((star_at(n,c,target,U,r) for r in (F(1),F(1,2))),key=lambda a:a[0])

def tree_tour(graph,c,target,U):
    """A binary unrooted tree indexed by integers. Each entry lists its neighbors."""
    a,b=target
    def table(u,parent):
        children=[v for v in graph[u] if v!=parent]
        if not children:return {(u,u):(0,None)}
        if len(children)!=2:raise ValueError('Expected an unrooted binary tree.')
        left=table(children[0],u);right=table(children[1],u)
        result={}
        for l,r in ((left,right),(right,left)):
            for i,(lv,lt) in l.items():
                for j,(rv,rt) in r.items():
                    ends=(i[0],j[1]); val=lv+c[key(i[1],j[0])]+rv
                    if ends not in result or result[ends][0]<val:
                        result[ends]=(val,(lt if lt is not None else i[0],rt if rt is not None else j[0]))
        return result
    def flatten(t):
        if isinstance(t,tuple):
            yield from flatten(t[0]);yield from flatten(t[1])
        else:yield t
    scores=table(graph[a][0],a)
    val,trace=max(((s+c[key(a,i)],trace) for (i,j),(s,trace) in scores.items() if j==b),
                  key=lambda z:z[0])
    return 2*U-val, [a,*flatten(trace)]
