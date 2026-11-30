from itertools import product, combinations
from functools import lru_cache

def fork(a,b):
    return b if a is None else a if b is None else (a,b)

def comb(xs):
    xs=list(xs)
    if not xs:return None
    ans=xs[0]
    for x in xs[1:]:ans=(ans,x)
    return ans

def labels(t):
    if t is None:return frozenset()
    if isinstance(t,str):return frozenset([t])
    return labels(t[0])|labels(t[1])

def trim(t,kept):
    if t is None:return None
    if isinstance(t,str):return t if t in kept else None
    return fork(trim(t[0],kept),trim(t[1],kept))

def lca_cluster(s,A):
    assert A and A<=labels(s)
    if isinstance(s,str):return labels(s)
    for c in s:
        if A<=labels(c):return lca_cluster(c,A)
    return labels(s)

def md(t,s):
    if t is None or isinstance(t,str):return True
    a,b=t;A,B=labels(a),labels(b)
    ok=bool(A&B) or (lca_cluster(s,A)!=lca_cluster(s,A|B) and lca_cluster(s,B)!=lca_cluster(s,A|B))
    return ok and md(a,s) and md(b,s)

def instance(n,clauses):
    assert n>=0
    P=[f'p{i}' for i in range(n)];N=[f'n{i}' for i in range(n)]
    Z=[f'z{i}' for i in range(n+1)]
    L=fork(comb(P),(comb(Z),('a','c')))
    R=fork(comb(N),('b','d'))
    B=(L,R);S=('h',B)
    blocks=[B]+[((P[i],N[i]),comb(Z)) for i in range(n)]
    for C in clauses:
        C=frozenset(C)
        blocks.append((trim(B,C|{'a','b'}),trim(B,C|{'c','d'})))
    G=comb([('h',x) for x in blocks])
    return G,S

def sat(n,clauses):
    return any(all(any((lit[0]=='p')==bool(bits[int(lit[1:])]) for lit in c) for c in clauses) for bits in product([0,1],repeat=n))

def check(n,clauses):
    G,S=instance(n,clauses);U=labels(S)
    assert len(U)==3*n+6 and labels(G)==U
    answers=[]; candidates=0
    for k in range(n+1):
        for D in combinations(sorted(U),k):
            kept=U-set(D)
            candidates+=1
            result=md(trim(G,kept),S)
            assert result==md(trim(G,kept),trim(S,kept))
            if result:answers.append(frozenset(D))
    expected=[]
    for bits in product([0,1],repeat=n):
        kept={('p' if bits[i] else 'n')+str(i) for i in range(n)}
        if all(set(c)&kept for c in clauses):expected.append(frozenset({('n' if bits[i] else 'p')+str(i) for i in range(n)}))
    assert set(answers)==set(expected),(n,clauses,answers,expected)
    return len(answers), candidates

if __name__=='__main__':
    import random,json
    rng=random.Random(171)
    cases=0;solutions=0;candidates=0
    for n in [0,1,2,3]:
        lits=[s+str(i) for i in range(n) for s in ['p','n']]
        if n<=1:
            possible=[list(c) for k in range(len(lits)+1) for c in combinations(lits,k)]
            formulas=[[possible[j] for j in range(len(possible)) if mask>>j&1] for mask in range(2**len(possible))]
        else:
            formulas=[[rng.sample(lits,rng.randrange(0,len(lits)+1)) for _ in range(rng.randrange(0,8))] for _ in range(40)]
        for clauses in formulas:
            s,c=check(n,clauses);solutions+=s;candidates+=c;cases+=1
    print(json.dumps(dict(status='pass',formula_instances=cases,deletion_sets_checked=candidates,
        exact_assignment_repair_pairs=solutions,full_species_sampling=True,
        species_restriction_invariance=True,includes_empty_and_tautological_clauses=True,
        largest_variable_count=3,method='exhaustive deletions via literal LCA compared with independent truth assignments'),indent=2))
