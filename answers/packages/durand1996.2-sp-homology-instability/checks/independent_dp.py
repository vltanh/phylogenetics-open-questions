"""Independent full-lattice DP and actual-column audit; no Lean compiler is used."""
from itertools import product, combinations

def optimum(words):
    k=len(words)
    states={ (0,)*k: (0,1) }
    for p in product(*(range(len(w)+1) for w in words)):
        if not any(p): continue
        best=10**9; ways=0
        for mask in range(1,1<<k):
            if any((mask>>i)&1 and p[i]==0 for i in range(k)):continue
            prev=tuple(p[i]-((mask>>i)&1) for i in range(k))
            col=[words[i][p[i]-1] if (mask>>i)&1 else '-' for i in range(k)]
            weight=sum(col[i]!=col[j] for i,j in combinations(range(k),2))
            val,count=states[prev];val+=weight
            if val<best:best,ways=val,count
            elif val==best:ways+=count
        states[p]=(best,ways)
    return states[tuple(map(len,words))]

def alignment(k,n,q):
    K=k-1;N=n+q*K;width=N+K
    rows=[];labels=[]
    for i in range(k):
        word='C'*(n+q*i)+'G'*(q*(K-i))
        rows.append(['-']*(K-i)+list(word)+['-']*i)
        labels.append([None]*(K-i)+list(range(N))+[None]*i)
    score=sum(rows[i][c]!=rows[j][c] for i,j in combinations(range(k),2)
              for c in range(width))
    retained=sum(labels[i][c] is not None and labels[i][c]==labels[j][c]
                 for i,j in combinations(range(k),2) for c in range(width))
    return score,retained,tuple(tuple(r) for r in rows)

def verify(k,n,q):
    words=['C'*n+'C'*(q*i)+'G'*(q*(k-1-i)) for i in range(k)]
    assert len(set(words))==k
    D=sum(j-i for i,j in combinations(range(k),2))
    opt,ways=optimum(words)
    assert (opt,ways)==(q*D,1)
    score,retained,rows=alignment(k,n,q)
    assert score==(q+1)*D
    assert retained==0
    assert all(any(row[c]!='-' for row in rows) for c in range(len(rows[0])))
    assert [''.join(row).replace('-','') for row in rows] == words
    print({'k':k,'prefix':n,'q':q,'optimum':opt,'optimal_alignments':ways,
           'constructed_score':score, 'retained_reference_pairs':retained})

if __name__=='__main__':
    for k,n,q in [(2,1,1),(2,4,3),(3,2,1),(3,4,2),(4,3,1),(4,4,2)]:
        verify(k,n,q)
