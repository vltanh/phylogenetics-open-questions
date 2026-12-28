"""True secondary matrices and exact cut selection for repeated words."""
from collections import Counter
from itertools import combinations, product


def edit_table(x,y,cost):
    d=[[0]*(len(y)+1) for _ in range(len(x)+1)]
    for i in range(len(x)+1):
        for j in range(len(y)+1):
            choices=[]
            if i:
                choices.append(d[i-1][j]+cost(x[i-1],None))
            if j:
                choices.append(d[i][j-1]+cost(None,y[j-1]))
            if i and j:
                choices.append(d[i-1][j-1]+cost(x[i-1],y[j-1]))
            d[i][j]=min(choices,default=0)
    return d


def secondary(x,y,cost):
    prefix=edit_table(x,y,cost)
    suffix=edit_table(x[::-1],y[::-1],cost)
    return [[prefix[i][j]+suffix[len(x)-i][len(y)-j]-prefix[-1][-1]
             for j in range(len(y)+1)] for i in range(len(x)+1)]


def regular_word(index):
    return ((index,0),(index,1),(index,0))


MARKER='r'


def constructed(n,edges,uniform=False):
    """Return words, pair weights and common metric for one graph."""
    edges={tuple(sorted(e)) for e in edges}
    colors={}
    for v in range(n):
        forbidden={colors[u] for u in colors if (u,v) in edges}
        colors[v]=next(c for c in range(4) if c not in forbidden)
    ids=list(range(n)) if uniform else [colors[i] for i in range(n)]
    words=[(MARKER,)*4]+[regular_word(i) for i in ids]
    def metric(a,b):
        if a==b:
            return 0
        if None in (a,b) or MARKER in (a,b):
            return 1
        owners=tuple(sorted((a[0],b[0])))
        return 1 if a[1]!=b[1] and (not uniform or owners in edges) else 2
    weights={(i,j):int(uniform or i==0 or (i-1,j-1) in edges)
             for i,j in combinations(range(n+1),2)}
    return words,weights,metric


def coalesced(words,cost,factors,anchor_cut):
    """Minimize the exact secondary objective with rank-one pair weights."""
    words=[tuple(w) for w in words]
    totals=Counter()
    for word,factor in zip(words[1:],factors[1:]):
        totals[word]+=factor
    types=list(totals)
    pairs=[(i,j,totals[types[i]]*totals[types[j]],secondary(types[i],types[j],cost))
           for i,j in combinations(range(len(types)),2)]
    unary=[(totals[w]*factors[0],secondary(words[0],w,cost)[anchor_cut]) for w in types]
    def score(cuts):
        return (sum(w*table[cuts[i]][cuts[j]] for i,j,w,table in pairs)
                +sum(w*row[j] for (w,row),j in zip(unary,cuts)))
    assignment=min(product(*(range(len(w)+1) for w in types)),key=score)
    expanded=dict(zip(types,assignment))
    return score(assignment),[anchor_cut]+[expanded[w] for w in words[1:]]
