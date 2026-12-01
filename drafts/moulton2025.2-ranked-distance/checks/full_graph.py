from itertools import combinations
from functools import cache
from collections import deque
from sys import argv

def transitions(state):
    for i,j in combinations(range(len(state)),2):
        a,b = state[i],state[j]
        orig = [c for k,c in enumerate(state) if k not in (i,j)]
        yield tuple(sorted(orig+[a|b]))
    for i,j,k in combinations(range(len(state)),3):
        orig = [c for l,c in enumerate(state) if l not in (i,j,k)]
        a,b,c = state[i],state[j],state[k]
        for x,y,z in [(a,b,c),(b,a,c),(a,c,b)]:
            yield tuple(sorted(orig+[x|y,y|z]))


def search(n):
    @cache
    def moves(state):
        return list(transitions(state))
    enc={}
    cover=[]
    def code(state):
        if state not in enc:
            enc[state]=len(cover)
            cover.append(state)
        return enc[state]
    def chains(path,states):
        if len(states)==2:
            yield path
            return
        for new in moves(states):
            yield from chains(path+(code(new),),new)
    routes=list(chains((),tuple(1<<i for i in range(n))))
    tree_states={i for i,state in enumerate(cover) if sum(x.bit_count() for x in state)==n}
    trees={i for i,c in enumerate(routes) if set(c)<=tree_states}
    cells={}
    members=[]
    neighbor=[]
    for i,c in enumerate(routes):
        row=[]
        for rank in range(len(c)):
            key=(rank,c[:rank]+c[rank+1:])
            if key not in cells:
                cells[key]=len(members)
                members.append([])
            k=cells[key]
            members[k].append(i)
            row.append(k)
        neighbor.append(row)
    print(n,len(routes),len(trees),len(members),flush=True)
    def bfs(start,only_trees):
        dist={start:0}; par={}; seen=set(); queue=deque([start])
        while queue:
            i=queue.popleft()
            for cell in neighbor[i]:
                if cell in seen: continue
                seen.add(cell)
                for j in members[cell]:
                    if j in dist or (only_trees and j not in trees):continue
                    dist[j]=dist[i]+1; par[j]=i;queue.append(j)
        return dist,par
    def ranked_shape(c):
        sub={1<<i:'x' for i in range(n)}
        before=set(sub)
        for r,state in enumerate([cover[k] for k in c]+[(2**n-1,)]):
            after=set(state)
            a,b=before-after
            u,=after-before
            sub[u]=str(r)+'('+','.join(sorted((sub[a],sub[b])))+')'
            before=after
        return sub[2**n-1]
    sources={}
    for i in trees:
        sources.setdefault(ranked_shape(routes[i]),i)
    for index,start in enumerate(sources.values()):
        tree_dist,_=bfs(start,True)
        net_dist,p=bfs(start,False)
        for end in trees:
            if net_dist[end]<tree_dist[end]:
                path=[end]
                while path[-1]!=start:path.append(p[path[-1]])
                print('SHORTCUT',n,tree_dist[end],net_dist[end])
                print([[cover[k] for k in routes[i]] for i in reversed(path)])
                return True
    print('isometric',n,len(sources),flush=True)


if __name__=='__main__':search(int(argv[1]))
