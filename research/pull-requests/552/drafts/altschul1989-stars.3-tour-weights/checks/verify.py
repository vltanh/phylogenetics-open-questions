"""Compare assignment and tour solvers with independent finite enumerations."""
from fractions import Fraction as F
from itertools import combinations,permutations,product
from weights import best_assignment,star,star_at,tree_tour,key

def star_vertices(n):
    pairs=list(combinations(range(n),2))
    out=[]
    def fill(j,capacity,v):
        if j==len(pairs):
            out.append(tuple(F(a,2) for a in v));return
        a,b=pairs[j]
        for k in range(1+min(capacity[a],capacity[b])):
            capacity[a]-=k;capacity[b]-=k
            fill(j+1,capacity,v+[k])
            capacity[a]+=k;capacity[b]+=k
    fill(0,[2]*n,[])
    return pairs,out

def compatible(order,splits):
    for side in splits:
        if sum((u in side)!=(v in side) for u,v in zip(order,order[1:]+order[:1]))!=2:
            return False
    return True

def tests():
    num=0
    for n in range(2,6):
        pairs,vertices=star_vertices(n)
        for seed in range(9):
            # Use an explicit feasible spoke-length budget.
            y=[(i*7+seed*11)%9+2 for i in range(n)]
            c={p:(p[0]*13+p[1]*7+19*seed)%(y[p[0]]+y[p[1]]+1) for p in pairs}
            for j,e in enumerate(pairs):
                bound,_=star(n,c,e,sum(y))
                exact=min((sum(y)-sum(z[k]*c[f] for k,f in enumerate(pairs) if f!=e))/z[j]
                          for z in vertices if z[j])
                assert exact==bound
                num+=1
    graph={0:[6],1:[6],2:[7],3:[8],4:[9],5:[9],6:[0,1,7],7:[6,2,8],8:[7,3,9],9:[8,4,5]}
    splits=[{0,1},{0,1,2},{4,5}]+[{i} for i in range(6)]
    pairs=list(combinations(range(6),2))
    checked=0
    for seed in range(7):
        length=[3+i for i in range(len(splits))]
        path={p:sum(v for s,v in zip(splits,length) if (p[0] in s)!=(p[1] in s)) for p in pairs}
        c={p:max(0,v-(0 if seed==0 else (seed+3*p[0]+2*p[1])%7)) for p,v in path.items()}
        for a,b in pairs:
            U=sum(length)+seed
            actual,order=tree_tour(graph,c,(a,b),U)
            candidates=([a,*mid,b] for mid in permutations(set(range(6))-{a,b}))
            expected=min(2*U-sum(c[key(i,j)] for i,j in zip(o,o[1:])) for o in candidates if compatible(o,splits))
            assert actual==expected and compatible(order,splits) and order[0]==a and order[-1]==b
            assert actual-path[a,b]==2*seed+sum(path[key(i,j)]-c[key(i,j)] for i,j in zip(order,order[1:]))
            checked+=1
    for strings,target,values in [(('0000','0001','0010','0011','0100'),(0,1),(2,1)),
                                   (('0000','0001','0010','0100','0111'),(0,4),(3,5))]:
        d=lambda a,b:sum(i!=j for i,j in zip(a,b))
        root=''.join('1' if k.count('1')>2 else '0' for k in zip(*strings))
        c={p:d(strings[p[0]],strings[p[1]]) for p in combinations(range(5),2)}
        U=sum(d(s,root) for s in strings)
        assert tuple(star_at(5,c,target,U,r)[0] for r in (F(1),F(1,2)))==values
    print(num,'star optimum comparisons;',checked,'constrained binary tour enumerations; both strict Hamming cases passed.')
if __name__=='__main__':tests()
