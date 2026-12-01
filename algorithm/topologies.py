"""Split decoder and local symmetries from the companion decorated-splits package."""
from collections import defaultdict
from itertools import combinations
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



from itertools import permutations, product


def partitions(items):
    if not items:
        yield ()
        return
    x,*tail=items
    for blocks in partitions(tail):
        yield (x,)+blocks
        for j,b in enumerate(blocks):
            yield blocks[:j]+(b|x,)+blocks[j+1:]


def bits(mask):
    return [1<<i for i in range(mask.bit_length()) if mask>>i&1]


def families(mask):
    if mask.bit_count()==1:
        yield (mask,)
        return
    for blocks in partitions(bits(mask)):
        if len(blocks)<2:
            continue
        for sub in product(*(families(b) for b in blocks)):
            yield (mask,)+sum(sub,())


def decorations(ports):
    d=len(ports)
    if d==3:
        yield 'point',()
    circles=set(); triples=set()
    for v in permutations(ports):
        circles.add(circular(v))
        for i in range(d+1):
            for j in range(i,d+1):
                ws=(v[:i],v[i:j],v[j:])
                if sum(not w for w in ws)<=1:
                    triples.add(theta(ws))
    yield from (('cycle',w) for w in sorted(circles))
    yield from (('theta',w) for w in sorted(triples))


def local_count(dec,first,second):
    tag,words=dec
    if tag=='point':
        return 1
    if tag=='cycle':
        return 2
    return 3 if any(first in w and second in w for w in words) else 4


def power_of_four(x):
    if x<=0:
        return None
    e=0
    while x%4==0:
        x//=4
        e+=1
    return e if x==1 else None


def diamond_counts(n,splits,ports,dist):
    full=(1<<n)-1
    def leaf(mask):
        return (mask&-mask).bit_length()-1
    def g(i,j):
        return dist[min(i,j),max(i,j)]
    counts={}
    if n==2:
        return {splits[0]:g(0,1)}
    def witnesses(side):
        if side.bit_count()==1:
            return [leaf(side)]
        return [leaf(mask) for mask in ports[side] if mask&side==mask][:2]
    for side in splits:
        # Each nonsingleton side has an internal endpoint with these child directions.
        left=witnesses(side); right=witnesses(full^side)
        if len(left)==len(right)==2:
            i,j=left;k,l=right
            twice=g(i,k)+g(j,l)-g(i,j)-g(k,l)
        else:
            if len(left)>1: left,right=right,left
            i,=left;j,k=right
            twice=g(i,j)+g(i,k)-g(j,k)
        if twice<0 or twice%2:
            return None
        counts[side]=twice//2
    for (i,j),length in dist.items():
        if sum(m for side,m in counts.items() if bool(side>>i&1)!=bool(side>>j&1))!=length:
            return None
    return counts


def candidates(n,counts):
    full=(1<<n)-1
    for splits0 in families(full^1):
        splits=sorted(splits0)
        _,parent,children=infrastructure(n,splits)
        branch=[s for s in splits if s.bit_count()>1]
        incident={s:children[s]+[full^s] for s in branch}
        endpoint_ports={}
        for s in splits:
            if s.bit_count()>1:
                endpoint_ports[s]=incident[s]
            if (full^s).bit_count()>1:
                endpoint_ports[full^s]=incident[parent[s]] if parent[s] else []
        for selected in product(*(decorations(incident[s]) for s in branch)):
            exps={}
            for (i,j),observed in counts.items():
                base=1
                for s,dec in zip(branch,selected):
                    dirs=incident[s]
                    a=next(p for p in dirs if p>>i&1)
                    b=next(p for p in dirs if p>>j&1)
                    if a!=b:
                        base*=local_count(dec,a,b)
                exp=power_of_four(observed//base) if observed%base==0 else None
                if exp is None:
                    break
                exps[i,j]=exp
            else:
                mult=diamond_counts(n,splits,endpoint_ports,exps)
                if mult is not None:
                    code={'n':n,'splits':splits,'diamonds':[[s,m] for s,m in mult.items() if m],
                          'nodes':[[s,*dec] for s,dec in zip(branch,selected)]}
                    yield code,decode(code)
