"""Independent exhaustive checks for the declared finite-scoring model."""
from reference import *
from itertools import product
from pathlib import Path
import json

# Evaluate every alignment using raw column scores.
def exhaustive_opt(s,x,y):
    return max(raw_score(s,a) for a in alignments(x,y))

# Independent two-table evaluator. Indices count consumed residues.
def fast_partitions(s,cols):
    x,y=rows(cols)
    m,n=len(x),len(y)
    f=[[Q(0)]*(n+1) for _ in range(m+1)]
    for i in range(1,m+1): f[i][0]=f[i-1][0]+s.left(x[i-1])
    for j in range(1,n+1): f[0][j]=f[0][j-1]+s.right(y[j-1])
    for i in range(1,m+1):
        for j in range(1,n+1):
            f[i][j]=max(f[i-1][j-1]+s.sub(x[i-1],y[j-1]),f[i-1][j]+s.left(x[i-1]),f[i][j-1]+s.right(y[j-1]))
    b=[[Q(0)]*(n+1) for _ in range(m+1)]
    for i in reversed(range(m)): b[i][n]=b[i+1][n]+s.left(x[i])
    for j in reversed(range(n)): b[m][j]=b[m][j+1]+s.right(y[j])
    for i in reversed(range(m)):
        for j in reversed(range(n)):
            b[i][j]=max(b[i+1][j+1]+s.sub(x[i],y[j]),b[i+1][j]+s.left(x[i]),b[i][j+1]+s.right(y[j]))
    i=j=0; out=[]
    for a,z in cols:
        di,dj=int(a is not None),int(z is not None)
        if di and dj:
            singleton=max(s.sub(a,z),s.left(a)+s.right(z))
        else: singleton=col_score(s,(a,z))
        out.append(f[i][j]+singleton+b[i+di][j+dj])
        i+=di;j+=dj
    return tuple(out)

counts={'pair_optima':0,'alignments':0,'gauge_cases':0,'padding_cases':0,'multiple_row_cases':0,
        'deficit_bounds':0,'witness_subproblems':0}
words=[tuple(p) for k in range(3) for p in product('AC',repeat=k)]
shifts=(Q(-9,20),Q(0),Q(9,20),Q(-4))
for x in words:
    for y in words:
        if not x and not y: continue
        base=Scores(); d=nw(base,x,y)
        assert d==exhaustive_opt(base,x,y);counts['pair_optima']+=1
        for a in alignments(x,y):
            ps=partitions(base,a);score0=raw_score(base,a);mass=len(x)+len(y)
            assert max(ps)<=d
            assert ps==fast_partitions(base,a)
            counts['alignments']+=1
            for c in shifts:
                s=Scores(c); ds=nw(s,x,y); q=partitions(s,a)
                assert ds==d+c*mass
                assert raw_score(s,a)==score0+c*mass
                assert q==tuple(p+c*mass for p in ps)
                assert q==fast_partitions(s,a)
                assert partition_deficit(s,a)==partition_deficit(base,a)
                regret=ordinary_regret(s,a)
                assert regret==ordinary_regret(base,a)>=0
                deficit=partition_deficit(s,a)
                singleton=sum((nw(s,*rows((p,))) for p in a),Q(0))
                assert ds-singleton<=deficit<=len(a)*(ds-singleton)
                assert regret<=deficit<=len(a)*regret
                assert (deficit==0)==(regret==0)
                counts['deficit_bounds']+=1
                u=ups(s,a)
                if ds<=0: assert u==0 and all(z<=0 for z in q)
                else: assert 0<=u<=1
                counts['gauge_cases']+=1
            for i in range(len(a)+1):
                padded=a[:i]+((None,None),)+a[i:]
                assert project(padded)==a
                assert partition_deficit(base,padded)==partition_deficit(base,a)
                assert ordinary_regret(base,padded)==ordinary_regret(base,a)
                counts['padding_cases']+=1

sm,sp=Scores(Q(-9,20)),Scores(Q(9,20))
assert partitions(Scores(),A)==(0,0,0,0)
assert partitions(Scores(),B)==(3,0,-3,-3,0)
assert (ups(sm,A),ups(sm,B),ups(sp,A),ups(sp,B))==(0,Q(1,5),Q(9,19),Q(37,95))
assert ups(sp,A+((None,None),))==Q(11,19)
assert partition_deficit(Scores(),A)==12 and partition_deficit(Scores(),B)==18
for s in (Scores(),sm,sp):
    for a in (A,B):
        subproblems=[a]
        for i in range(len(a)): subproblems.extend((a[:i],a[i:i+1],a[i+1:]))
        for b in subproblems:
            assert nw(s,*rows(b))==exhaustive_opt(s,*rows(b))
            counts['witness_subproblems']+=1
# Reoptimizing a bad singleton hides its loss.
class BadMismatch(Scores):
    def sub(self,a,b): return Q(1 if a==b else -3)
bad=BadMismatch(); bad_singleton=decode('A','C')
assert partition_deficit(bad,bad_singleton)==0
assert ordinary_regret(bad,bad_singleton)==1
assert nw(bad,*rows(bad_singleton))==exhaustive_opt(bad,*rows(bad_singleton))
# Enumerate assignments, including interleaved copies of both rows.
for n in range(2,8):
    for bits in product((0,1), repeat=n):
        r=sum(bits)
        if r==0 or r==n:
            continue
        mixed=r*(n-r)
        pairs=n*(n-1)//2
        a=[tuple(p[i] for p in A) for i in bits]
        b=[tuple(p[i] for p in B) for i in bits]
        for msa in (a,b):
            assert all(any(z is not None for z in p) for p in zip(*msa))
            assert all([z for z in row if z is not None]==list("AAA") for row in msa)
        assert family_ups(sm,a)-family_ups(sm,b)==Q(-mixed,5*pairs)
        assert family_ups(sp,a)-family_ups(sp,b)==Q(8*mixed,95*pairs)
        for c in shifts:
            s=Scores(c)
            assert family_deficit(s,a)-family_deficit(s,b)==-6*mixed
            assert sum(raw_score(s,x)-raw_score(s,y)
                       for x,y in zip(msa_pairs(a),msa_pairs(b),strict=True))==3*mixed
        counts['multiple_row_cases']+=1

for bad_rows in (("A", "AA"), ("A",)):
    try:
        family_deficit(base, bad_rows)
    except ValueError:
        continue
    raise AssertionError("Invalid row lengths or missing partner")

result={'status':'passed','exact_counts':counts,
        'central_witness':{'minus':['0','1/5'],'plus':['9/19','37/95'], 'projected_deficits':[12,18]},
        'scope':'rational dynamic programming, explicit alignments and replicated rows'}
print(json.dumps(result,indent=2))
Path(__file__).with_name('verification.json').write_text(json.dumps(result,indent=2)+'\n')
