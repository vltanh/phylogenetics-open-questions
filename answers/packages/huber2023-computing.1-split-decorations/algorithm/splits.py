"""Canonical split code for simple unrooted binary networks of level at most two."""
from collections import Counter,defaultdict
from itertools import combinations
from math import factorial,comb
import argparse
import json


def circular(order):
    seq=tuple(order)
    return min(t[i:]+t[:i] for t in (seq,seq[::-1]) for i in range(len(seq)))


def theta(words):
    a=tuple(sorted(map(tuple,words)))
    b=tuple(sorted(x[::-1] for x in a))
    return min(a,b)


def infrastructure(n,splits):
    if n<2:
        raise ValueError('require at least two taxa')
    full=(1<<n)-1
    all_but=full-1
    if len(set(splits))!=len(splits) or any(not 0<s<=all_but or s&1 for s in splits):
        raise ValueError('invalid away-from-outgroup split mask')
    if all_but not in splits or any(1<<i not in splits for i in range(1,n)):
        raise ValueError('missing pendant split')
    if any(a&b not in (0,a,b) for a,b in combinations(splits,2)):
        raise ValueError('incompatible splits')
    parent={}
    children=defaultdict(list)
    for a in splits:
        supers=[b for b in splits if b!=a and a&b==a]
        parent[a]=min(supers,key=int.bit_count) if supers else 0
        children[parent[a]].append(a)
    return full,parent,children


def adjacencies(edges):
    adj=defaultdict(set)
    for a,b in edges:
        if a==b or b in adj[a]:
            raise ValueError('simple undirected graph required')
        adj[a].add(b)
        adj[b].add(a)
    return adj


def bridge_blocks(adj):
    start=next(iter(adj))
    depth={start:0}; low={start:0}; bridges=set()
    stack=[(start,None,iter(adj[start]))]
    while stack:
        v,parent,neighbors=stack[-1]
        try:
            w=next(neighbors)
        except StopIteration:
            stack.pop()
            if parent is not None:
                low[parent]=min(low[parent],low[v])
                if low[v]>depth[parent]:
                    bridges.add(frozenset((parent,v)))
            continue
        if w==parent:
            continue
        if w in depth:
            low[v]=min(low[v],depth[w])
            continue
        depth[w]=low[w]=len(depth)
        stack.append((w,v,iter(adj[w])))
    if len(depth)!=len(adj):
        raise ValueError('disconnected graph')
    comp={}
    for v in adj:
        if v in comp:
            continue
        stack=[v]
        while stack:
            u=stack.pop()
            if u in comp:
                continue
            comp[u]=v
            stack.extend(w for w in adj[u] if frozenset((u,w)) not in bridges)
    return bridges,comp


def shape(inside,adj,ports):
    if len(inside)==1:
        return ('point',())
    inner={v:adj[v]&inside for v in inside}
    r=sum(map(len,inner.values()))//2-len(inside)+1
    if r not in (1,2) or any((len(nbr)==2)!=(v in ports) for v,nbr in inner.items()):
        raise ValueError('not a binary level-2 blob')
    if r==1:
        start=next(iter(inside))
        order=[ports[start]]
        previous=start
        v=next(iter(inner[start]))
        while v!=start:
            order.append(ports[v])
            previous,v=v,next(iter(inner[v]-{previous}))
        return ('cycle',circular(order))
    hubs=[v for v in inside if len(inner[v])==3]
    if len(hubs)!=2:
        raise ValueError('invalid theta generator')
    a,b=hubs
    lists=[]
    for v in inner[a]:
        previous=a
        path=[]
        while v!=b:
            path.append(ports[v])
            previous,v=v,next(iter(inner[v]-{previous}))
        lists.append(path)
    return ('theta',theta(lists))


def encode(edges,leaves):
    n=len(leaves); full=(1<<n)-1
    adj=adjacencies(edges)
    if n<2 or len(set(leaves))!=n or set(leaves)!={v for v in adj if len(adj[v])==1} or any(
            len(nbr) not in (1,3) for nbr in adj.values()):
        raise ValueError('expected distinct named leaves and cubic internal vertices')
    bridges,comp=bridge_blocks(adj)
    block_nodes=defaultdict(set); tree=defaultdict(list)
    for v,b in comp.items():
        block_nodes[b].add(v)
    for edge in bridges:
        v,w=edge
        tree[comp[v]].append((comp[w],v,w))
        tree[comp[w]].append((comp[v],w,v))
    root=comp[leaves[0]]
    leafmask={comp[v]:1<<i for i,v in enumerate(leaves)}
    descendants={}; parent={root:None}; order=[root]
    for b in order:
        for c,_,_ in tree[b]:
            if c not in parent:
                parent[c]=b; order.append(c)
    for b in reversed(order):
        descendants[b]=leafmask.get(b,0)
        for c,_,_ in tree[b]:
            if parent.get(c)==b:
                descendants[b]|=descendants[c]
    multiplicity=Counter(descendants[b] for b in order if b!=root)
    if 0 in multiplicity:
        raise ValueError('a bridge has a leafless side')
    shapes={}
    for b in order:
        if b in leafmask:
            continue
        directions=[(v,descendants[c] if parent.get(c)==b else full^descendants[b])
                    for c,v,w in tree[b]]
        ports=dict(directions)
        tag,word=shape(block_nodes[b],adj,ports)
        if len(directions)==2:
            if tag!='theta':
                raise ValueError('two-port blob must be a diamond')
        elif len(directions)>=3:
            shapes[descendants[b]]=(tag,word)
        else:
            raise ValueError('leafless terminal blob')
    return {'n':n,'splits':sorted(multiplicity),
            'diamonds':[[s,multiplicity[s]-1] for s in sorted(multiplicity) if multiplicity[s]>1],
            'nodes':[[s,*shapes[s]] for s in sorted(shapes)]}


def decode(code):
    n=code['n']; splits=code['splits']
    full,parent,children=infrastructure(n,splits)
    diamonds=dict(code['diamonds'])
    nodes={s:(tag,word) for s,tag,word in code['nodes']}
    if len(diamonds)!=len(code['diamonds']) or any(s not in parent or m<1 for s,m in diamonds.items()):
        raise ValueError('invalid diamond multiplicities')
    if len(nodes)!=len(code['nodes']) or set(nodes)!={s for s in splits if s.bit_count()>1}:
        raise ValueError('one decoration per internal skeleton vertex required')
    nxt=n; edges=[]
    def fresh():
        nonlocal nxt
        v=nxt; nxt+=1
        return v
    def blob(tag,word,ports):
        if tag=='point':
            if len(ports)!=3 or word:
                raise ValueError('bare point requires three ports')
            v=fresh()
            return dict.fromkeys(ports,v)
        words=[tuple(word)] if tag=='cycle' else list(map(tuple,word))
        flat=[p for w in words for p in w]
        if set(flat)!=set(ports) or len(flat)!=len(ports):
            raise ValueError('wrong port coverage')
        vertices={p:fresh() for p in ports}
        if tag=='cycle':
            if len(ports)<3:
                raise ValueError('short cycle')
            path=[vertices[p] for p in flat]
            edges.extend(zip(path,path[1:]+path[:1]))
        elif tag=='theta':
            if len(words)!=3 or sum(not w for w in words)>1:
                raise ValueError('invalid theta paths')
            a,b=fresh(),fresh()
            for w in words:
                path=[a,*[vertices[p] for p in w],b]
                edges.extend(zip(path,path[1:]))
        else:
            raise ValueError('unknown local blob')
        return vertices
    table={0:{full-1:0}}
    for s in splits:
        if s.bit_count()==1:
            table[s]={full^s:s.bit_length()-1}
        else:
            table[s]=blob(*nodes[s],children[s]+[full^s])
    for s in splits:
        start=table[parent[s]][s]
        for _ in range(diamonds.get(s,0)):
            ports=[s,full^s]
            diamond=blob('theta',((),(s,),(full^s,)),ports)
            edges.append((start,diamond[full^s]))
            start=diamond[s]
        edges.append((start,table[s][full^s]))
    return {'edges':edges,'leaves':list(range(n))}


def theta_count(d):
    if d<2:
        return 0
    return (factorial(d)*(comb(d-1,2)+3*(d-1))//6+int(d<=3))//2


def fiber(n,splits,max_rank,allow_diamonds=True):
    _,_,children=infrastructure(n,splits)
    poly=[1]+[0]*max_rank
    for s in splits:
        if s.bit_count()==1:
            continue
        d=len(children[s])+1
        a=[int(d==3),factorial(d-1)//2,theta_count(d)]
        poly=[sum(a[j]*poly[r-j] for j in range(min(2,r)+1)) for r in range(max_rank+1)]
    if allow_diamonds:
        for _ in splits:
            for r in range(2,max_rank+1):
                poly[r]+=poly[r-2]
    return poly


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('operation',choices=['encode','decode','count'])
    p.add_argument('file',help='JSON graph or split code')
    p.add_argument('--rank',type=int,default=4)
    args=p.parse_args()
    with open(args.file) as stream: data=json.load(stream)
    if args.operation=='encode': ans=encode(data['edges'],data['leaves'])
    elif args.operation=='decode': ans=decode(data)
    else: ans=fiber(data['n'],data['splits'],args.rank)
    print(json.dumps(ans))
