from functools import lru_cache
from itertools import product

@lru_cache(None)
def paths(i,j,last='',restricted=True):
    if i==0 and j==0: return ((),)
    out=[]
    if i and (not restricted or last!='V'):
        out += [('H',)+p for p in paths(i-1,j,'H',restricted)]
    if j and (not restricted or last!='H'):
        out += [('V',)+p for p in paths(i,j-1,'V',restricted)]
    if i and j:
        out += [('D',)+p for p in paths(i-1,j-1,'D',restricted)]
    return tuple(out)

def literal(path,M,N):
    Q=[0]*M; R=[0]*N; D=0; i=j=d=0
    for step in path:
        left=step in ('H','D'); right=step in ('V','D')
        ac=[left and m==i for m in range(M)]
        bc=[right and n==j for n in range(N)]
        for m,n in product(range(M),range(N)):
            if ac[m] and bc[n]: D+=5
            elif ac[m] or bc[n]: D+=1
            if ((Q[m]<=R[n] and not ac[m] and bc[n]) or
                (Q[m]>=R[n] and ac[m] and not bc[n])):
                D+=2
        Q=[0 if ac[m] else Q[m]+1 for m in range(M)]
        R=[0 if bc[n] else R[n]+1 for n in range(N)]
        i+=left; j+=right; d+=step=='D'
    L=tuple(q<=r for q,r in product(Q,R))
    Rb=tuple(q>=r for q,r in product(Q,R))
    assert D==3*(i*N+j*M)-d
    assert sum(L)+sum(Rb)==M*N+(M-i)*(N-j)+d
    return {'D':D,'E':D+2*sum(L),'F':D+2*sum(Rb),
            'G':D+2*(sum(L)+sum(Rb)),'L':L,'R':Rb}

def passes(a,b,key):
    if (a['L'],a['R'])==(b['L'],b['R']): return True
    if key=='D': return any(x<y for x,y in zip(a['L']+a['R'],b['L']+b['R']))
    if key=='E': return any(x>y for x,y in zip(a['L'],b['L'])) or any(x<y for x,y in zip(a['R'],b['R']))
    if key=='F': return any(x<y for x,y in zip(a['L'],b['L'])) or any(x>y for x,y in zip(a['R'],b['R']))
    return a['D']<b['G']

if __name__=='__main__':
    path_checks=0; compare_checks=0; dominance_checks=0; counts=[]
    for M,N in [(1,1),(2,2),(3,3),(4,4),(3,5),(5,3)]:
        for i in range(M+1):
            for j in range(N+1):
                for restricted in (True,False):
                    seqs=paths(i,j,'',restricted)
                    data=[literal(p,M,N) for p in seqs]
                    assert len({(x['L'],x['R']) for x in data})==len(data)
                    path_checks+=len(data)
                    for a in data:
                        for b in data:
                            if (a['L'],a['R'])==(b['L'],b['R']): continue
                            loss=sum((bl and not al) or (br and not ar) for al,ar,bl,br in zip(a['L'],a['R'],b['L'],b['R']))
                            assert a['D'] < b['D']+2*loss
                            dominance_checks+=1
                    for key in ('D','E','F','G'):
                        minimum=min(x[key] for x in data)
                        refs=[x for x in data if x[key]==minimum]
                        for a in data:
                            for b in refs:
                                assert passes(a,b,key),(M,N,i,j,key,a,b)
                                compare_checks+=1
        counts.append((M,N,len(paths(M,N))))
    for k in range(1,6):
        seen=set()
        for symbols in product(range(3),repeat=k):
            p=tuple(c for z in symbols for c in ('DDD','HDVD','VDHD')[z])
            a=literal(p,3*k,3*k)
            sig=(a['L'],a['R']); assert sig not in seen;seen.add(sig)
        assert len(seen)==3**k
    print({'literal_paths_checked':path_checks,'pruning_checks_all_tied_references':compare_checks,
           'pairwise_dominance_checks':dominance_checks, 'restricted_terminal_counts':counts,'ternary_block_family':'3^k for k=1..5'})
