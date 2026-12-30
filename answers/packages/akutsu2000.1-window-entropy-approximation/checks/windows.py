"""Walsh sign encoding and directional decoding for abstract finite windows."""
from fractions import Fraction as F
from itertools import permutations
from math import log2


def options(strings,length):
    if not strings or length < 1 or any(len(s)<length for s in strings):
        raise ValueError('each nonempty row must contain a full positive-length window')
    return [sorted({s[i:i+length] for i in range(len(s)-length+1)}) for s in strings]


def score(selection,background):
    n=len(selection)
    length=len(selection[0])
    total=0.0
    for col in zip(*selection):
        for a,q in background.items():
            f=col.count(a)/n
            if f:
                total += f*log2(f/float(q))
    return total/length


def exact_key(selection,background):
    """Exponentiated nL-times information, for exact comparisons with rational q."""
    n=len(selection)
    val=F(1)
    for col in zip(*selection):
        for a,q in background.items():
            k=col.count(a)
            if k:
                val *= (F(k,n)/F(q))**k
    return val


def row_vectors(rows,background):
    if not background or sum(map(F,background.values()))!=1 or any(q<=0 for q in background.values()):
        raise ValueError('positive rational background of total mass 1 required')
    alphabet=tuple(background)
    if any(a not in background for row in rows for w in row for a in w):
        raise ValueError('letter outside background support')
    return [[tuple(F(ch==a)-background[a] for ch in word for a in alphabet) for word in row] for row in rows]


def walsh(i,j):
    return (-1)**((i&j).bit_count()%2)


def encode(vectors):
    pcols=[]
    centers=[]
    for row in vectors:
        n=1<<(len(row)-1).bit_length()
        padded=row+[row[-1]]*(n-len(row))
        transformed=[tuple(sum(walsh(i,j)*v[k] for i,v in enumerate(padded))/n
                           for k in range(len(row[0]))) for j in range(n)]
        centers.append(transformed[0])
        pcols.extend(transformed[1:])
    return [tuple(map(sum,zip(*centers)))]+pcols


def dot(a,b,weights):
    return sum(x*y*w for x,y,w in zip(a,b,weights))


def decode(rows,vectors,direction,weights):
    projections=[[dot(v,direction,weights) for v in row] for row in vectors]
    hi=[max(range(len(row)),key=row.__getitem__) for row in projections]
    lo=[min(range(len(row)),key=row.__getitem__) for row in projections]
    def objective(choice):
        return abs(sum(row[i] for i,row in zip(choice,projections)))
    keep=max((hi,lo),key=objective)
    return [row[i] for row,i in zip(rows,keep)]


def best_column(rows,q):
    winner=[row[0] for row in rows]
    for j in range(len(winner[0])):
        for order in permutations(q):
            rank={a:i for i,a in enumerate(order)}
            candidate=[max(row,key=lambda w:rank[w[j]]) for row in rows]
            if exact_key(candidate,q)>exact_key(winner,q):
                winner=candidate
    return winner


def solve(strings,length,background,seed=0,rounds=32,*,column_limit=5):
    """Numerical SDP with optional column enumeration for bounded alphabets."""
    import numpy as np
    import cvxpy as cp
    q={a:F(x) for a,x in background.items()}
    rows=options(strings,length)
    v=row_vectors(rows,q)
    columns=encode(v)
    wt=tuple(1/p for _ in range(length) for p in q.values())
    gram=np.array([[float(dot(a,b,wt)) for b in columns] for a in columns])
    winner=best_column(rows,q) if len(q)<=column_limit else [row[0] for row in rows]
    if not gram.any():
        return winner
    size=len(columns)
    mat=cp.Variable((size,size),symmetric=True)
    problem=cp.Problem(cp.Maximize(cp.sum(cp.multiply(gram,mat))),
                       [mat >> 0,cp.diag(mat)==1])
    problem.solve(solver='CLARABEL')
    if mat.value is None or not np.all(np.isfinite(mat.value)):
        raise RuntimeError('numerical SDP solver did not return a feasible correlation matrix')
    eig,V=np.linalg.eigh((mat.value+mat.value.T)/2)
    embedding=V * np.sqrt(np.maximum(eig,0))
    rng=np.random.default_rng(seed)
    for _ in range(rounds):
        signs=np.where(embedding@rng.normal(size=size)>=0,1,-1)
        signs*=signs[0]
        direction=tuple(sum(int(s)*col[k] for col,s in zip(columns,signs)) for k in range(len(wt)))
        candidate=decode(rows,v,direction,wt)
        if exact_key(candidate,q)>exact_key(winner,q):
            winner=candidate
    return winner
