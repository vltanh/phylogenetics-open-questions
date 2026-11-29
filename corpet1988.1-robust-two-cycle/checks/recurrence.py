"""Literal S/M recurrence, separate from the exhaustive-path checker.

This implements Corpet (1988), pp.10882–10884. It is a research reproducer,
not a replacement for the current MULTALIN program.
"""
from fractions import Fraction
from functools import lru_cache
import random,json,time

def align(P,Q,g=2,D=None,tie=0):
    # columns each tuple of chars; absent gap -
    p,q=len(P[0]),len(Q[0]); m,n=len(P),len(Q)
    if D is None: D=lambda a,b:4 if a==b else 0
    w=[[sum(D(a,b) for a in A for b in B if a!='-' and b!='-') for B in Q] for A in P]
    S=[[0]*n for _ in range(m)]; path=[[None]*n for _ in range(m)]
    M=[[(-10**9,None)]*(n+1) for _ in range(m+1)]
    for i in reversed(range(m)):
      for j in reversed(range(n)):
       if i==m-1 or j==n-1: S[i][j]=w[i][j]; path[i][j]=[(i,j)]
       else:
        diag=S[i+1][j+1]; jump=M[i+1][j+1][0]-g*p*q
        a,b=(i+1,j+1) if diag>=jump else M[i+1][j+1][1]
        S[i][j]=w[i][j]+max(diag,jump); path[i][j]=[(i,j)]+path[a][b]
       vals=[(S[i][j],(i,j)),M[i+1][j],M[i][j+1]]
       M[i][j]=max(vals,key=lambda v:(v[0],(-v[1][0],-v[1][1]) if v[1] else (-999,-999)))
    starts=[(0,j) for j in range(n)]+[(i,0) for i in range(1,m)]
    a,b=max(starts,key=lambda ij:(S[ij[0]][ij[1]],-sum(ij),-ij[0]))
    pairs=path[a][b]; out=[]; ii=jj=0
    for i,j in pairs:
     while ii<i:out.append(P[ii]+('-',)*q);ii+=1
     while jj<j:out.append(('-',)*p+Q[jj]);jj+=1
     out.append(P[i]+Q[j]);ii=i+1;jj=j+1
    while ii<m:out.append(P[ii]+('-',)*q);ii+=1
    while jj<n:out.append(('-',)*p+Q[jj]);jj+=1
    return tuple(out),Fraction(S[a][b],p*q)

def rows_to_cols(rows):return tuple(tuple(s[i] for s in rows) for i in range(len(rows[0])))
def pair_score(P,i,j,g,D):
    cols=[(col[i],col[j]) for col in P if col[i]!='-' or col[j]!='-']
    joint=[k for k,(a,b) in enumerate(cols) if a!='-' and b!='-']
    if not joint:return 0
    cols=cols[joint[0]:joint[-1]+1]
    score=sum(D(a,b) for a,b in cols if a!='-' and b!='-')
    for row in (0,1):
        previous=False
        for col in cols:
            gap=col[row]=='-'
            if gap and not previous:score-=g
            previous=gap
    return score

def cluster(scores,N):
    active=[(i,) for i in range(N)]; trees={a:a[0] for a in active}
    while len(active)>1:
      cs=[(Fraction(sum(scores[i][j] for i in a for j in b),len(a)*len(b)),a,b) for ia,a in enumerate(active) for b in active[ia+1:]]
      v,a,b=max(cs,key=lambda x:(x[0],tuple(-u for u in x[1]),tuple(-u for u in x[2])))
      c=tuple(sorted(a+b));trees[c]=(trees[a],trees[b]);active.remove(a);active.remove(b);active.append(c);active.sort()
    return trees[active[0]]
def progressive(T,seqs,g,D):
    if isinstance(T,int):return tuple((a,) for a in seqs[T]),[T]
    P,ids=progressive(T[0],seqs,g,D);Q,jds=progressive(T[1],seqs,g,D)
    R,sc=align(P,Q,g,D);return R,ids+jds

def recalc(T,seqs,g,D):
    A,ids=progressive(T,seqs,g,D);N=len(seqs)
    A=tuple(tuple(col[ids.index(i)] for i in range(N)) for col in A)
    scores=[[pair_score(A,i,j,g,D) for j in range(N)] for i in range(N)]
    return cluster(scores,N),A,scores

def run(seqs,g=2,D=None):
    if D is None:D=lambda a,b:4 if a==b else 0
    N=len(seqs);scores=[[0]*N for _ in seqs]
    for i in range(N):
     for j in range(i):
      P,s=align(tuple((a,) for a in seqs[i]),tuple((a,) for a in seqs[j]),g,D)
      scores[i][j]=scores[j][i]=int(s)
    T=cluster(scores,N);states={};trace=[]
    for k in range(100):
     if T in states:
      return k-states[T],trace,states[T]
     states[T]=k
     T1,A,ss=recalc(T,seqs,g,D);trace.append((T,A,ss));T=T1
    raise RuntimeError

if __name__ == '__main__':
    words=['BCAAC','ABCCC','ABABC','CABABAC']
    table={'AA':16,'AB':15,'AC':1,'BB':29,'BC':9,'CC':19}
    period,trace,begin=run(words,13,lambda a,b:table[''.join(sorted(a+b))])
    assert (period,begin)==(2,0)
    for T,A,S in trace:
        print('tree',T)
        print('rows', [''.join(c[i] for c in A) for i in range(4)])
        print('scores',[S[i][j] for i in range(4) for j in range(i+1,4)])
    print('period',period,'transient',begin)
