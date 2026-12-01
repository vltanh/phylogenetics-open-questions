"""Enumerate unordered tree shapes and make all permitted equal-leaf replacements."""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from locality import classify, evaluate, mad, variance, comb


@lru_cache(None)
def trees(n):
    if n == 1:
        return ((),)
    shapes = []
    def children(left, minimum, chosen):
        if left == 0:
            if len(chosen) >= 2:
                shapes.append(tuple(t for _,t in chosen))
            return
        for size in range(minimum,left+1):
            if size == n:
                continue
            for t in trees(size):
                if chosen and (size,t) < chosen[-1]:
                    continue
                children(left-size,size,chosen+[(size,t)])
    children(n,1,[])
    return tuple(shapes)


def direct_tests():
    count=0
    for allowed in [{2},{2,3},{2,4},{3,4}]:
        for f in [{0:2,2:1,3:2,4:3},{0:2,2:2,3:1,4:0}]:
            weights = {i:F(f[i]) for i in allowed}
            result = classify(weights)
            if result["local"]:
                for n in range(1,8):
                    sizes = set()
                    for t in trees(n):
                        def valid(u): return not u or (len(u) in allowed and all(valid(v) for v in u))
                        if valid(t):
                            size=evaluate(t,f.__getitem__,mad)[1]
                            sizes.add(size);count+=1
                            assert size == n*f[0]+(n-1)*F(result["slope"])
                    assert len(sizes)<=1
            else:
                (p,q),(i,j)=result["comb_degrees"],result["internal_counts"]
                a,b=comb(p,i),comb(q,j)
                ar=result["test_root_degree"]
                for dis in (mad,variance,lambda x: int(len(set(x))>1)):
                    ev=lambda t: evaluate(t,f.__getitem__,dis)
                    n1,s1,c1=ev(a); n2,s2,c2=ev(b)
                    assert n1==n2 and s1!=s2
                    assert ev((b,)+(a,)*(ar-1))[2]-ev((a,)*ar)[2] > c2-c1
    return count


def first_failure(k, dis):
    f=lambda r: F(1 if r==0 or r==k else 0)
    ev=lru_cache(None)(lambda t: evaluate(t,f,dis))
    bysize=defaultdict(list)
    for n in range(1,2*k+1):
        for tree in trees(n):
            bysize[n].append(tree)
    # Check every one-ancestor context. Failure at any depth implies failure of
    # one of its single-ancestor increments.
    for n in range(2,2*k+1):
        for t in trees(n):
            parent=ev(t)[2]
            for i,old in enumerate(t):
                for new in bysize[ev(old)[0]]:
                    repl=t[:i]+(new,)+t[i+1:]
                    if ev(repl)[2]-parent != ev(new)[2]-ev(old)[2]:
                        return n
    raise AssertionError("expected a witness")


def main():
    count = direct_tests()
    for k in [3,4]:
        assert first_failure(k,mad)==k+1
        assert first_failure(k,variance)==k+1
        assert first_failure(k,lambda x: int(len(set(x))>1))==2*k
    f=lambda r:F({0:1,2:1,3:4,4:0}.get(r,0))
    a,b=comb(2,2),comb(3,1)
    for r in (2,3,4):
        for dis in (mad,variance):
            ev=lambda t:evaluate(t,f,dis)
            n,x,c=ev(a); _,y,d=ev(b)
            first,second=a,b
            gap=y-x
            for h in range(1,9):
                first=(first,)+((),)*(r-1)
                second=(second,)+((),)*(r-1)
                defect=ev(second)[2]-ev(first)[2]-(d-c)
                if dis==mad:
                    assert defect==h*gap/r
                else:
                    alpha=f(r)+(r-1)*f(0)
                    assert defect==(h*(2*gap*(x-f(0))+gap**2)+alpha*gap*h*(h-1))/r
    for p,q in combinations([2,3,4,5],2):
        u=(((),)*q,)*p
        v=(((),)*p,)*q
        f=lambda k: F(1 if k==0 else k-1)
        assert u!=v and evaluate((u,)+(v,)*(p-1),f,variance)[2]==0
    print(f"{count} local shape evaluations, six exhaustive first-witness tests, "
          "48 path-defect comparisons and six zero-score asymmetric constructions passed.")


if __name__=="__main__":
    main()
