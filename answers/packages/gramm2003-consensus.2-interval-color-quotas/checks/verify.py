"""Compare to labelled vertex-by-vertex coloring; independently exercise decoder."""
from itertools import product
from pathlib import Path
from random import Random
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from color_quotas import solve,validate,distribute


def brute(data):
    labels=[i for i,n in enumerate(data['sizes']) for _ in range(n)]
    colors=[j for j,t in enumerate(data['templates']) for _ in range(t['colors'])]
    for assigned in product(range(len(colors)),repeat=len(labels)):
        if len(set(assigned)) != len(colors): continue
        def good(c,j):
            t=data['templates'][j]
            row=[sum(a==c and z==i for a,z in zip(assigned,labels)) for i in range(len(data['sizes']))]
            support=[i for i,v in enumerate(row) if v]
            if 'supports' in t and support not in t['supports']: return False
            if any(row[i]>1 for i in data.get('cliques',[])): return False
            if any(row[i]>0 and row[k]>0 for i,k in data.get('edges',[])): return False
            order=t.get('order',list(range(len(row))))
            return all(lo<=sum(row[i] for i in order[a:b])<=hi for a,b,lo,hi in t['quotas'])
        if all(good(c,j) for c,j in enumerate(colors)): return True
    return False


def main():
    count=0
    for d in range(1,5):
        for total in product(range(4),repeat=d):
            for m in range(1,6):
                order=tuple(reversed(range(d)))
                runs=distribute(total,order,m)
                assert sum(n for n,row in runs)==m and len(runs)<=d+1
                assert all(sum(n*row[i] for n,row in runs)==total[i] for i in range(d))
                for a in range(d):
                    for b in range(a+1,d+1):
                        required=sum(total[i] for i in order[a:b])
                        assert all(sum(row[i] for i in order[a:b]) in {required//m,-(-required//m)} for _,row in runs)
                count+=1
    print('aggregate/row/interval decoder cases:',count)
    rng=Random(19)
    yes=0
    for test in range(240):
        d=rng.randrange(1,4)
        sizes=[rng.randrange(1,3) for _ in range(d)]
        data=dict(sizes=sizes,cliques=[i for i in range(d) if rng.randrange(2)],
                  edges=[[i,j] for i in range(d) for j in range(i) if rng.randrange(2)],templates=[])
        for _ in range(rng.randrange(1,3)):
            order=rng.sample(range(d),d)
            quotas=[]
            for a in range(d):
                for b in range(a+1,d+1):
                    if rng.randrange(5)==0:
                        lo=rng.randrange(3); quotas.append([a,b,lo,rng.randrange(lo,sum(sizes)+2)])
            t=dict(colors=rng.randrange(3),order=order,quotas=quotas)
            if rng.randrange(4)==0:
                t['supports']=[[i for i in range(d) if mask>>i&1] for mask in range(1,2**d) if rng.randrange(3)]
            data['templates'].append(t)
        out=solve(data)
        assert (out is not None)==brute(data)
        if out is not None:
            assert validate(data,out);yes+=1
    print('labelled-coloring comparisons: 240; satisfiable:',yes)
    M=10**32+7
    large=dict(sizes=[M,2*M,M+1],cliques=[0],templates=[
        dict(colors=M,order=[0,1,2],quotas=[[0,2,3,3],[1,3,3,4],[0,3,4,5]])])
    out=solve(large)
    assert out and validate(large,out)
    print('binary counts above 10^32 checked; compressed rows:',sum(len(b['runs']) for b in out))
    for weights in ((2,3,5),(2,2,6),(1,4,8),(1,1,1)):
        for target in range(1,sum(weights)):
            data=dict(sizes=[target,sum(weights)-target],edges=[[0,1]],templates=[
                dict(colors=1,quotas=[[0,2,v,v]]) for v in weights])
            out=solve(data)
            subset=any(sum(x for x,i in zip(weights,mask) if i)==target for mask in product([0,1],repeat=len(weights)))
            assert (out is not None)==subset and (out is None or validate(data,out))
    print('complete bipartite capacity reductions checked for all interior targets')


if __name__=='__main__': main()
