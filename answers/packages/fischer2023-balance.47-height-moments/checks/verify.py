from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb
from height import catalan,height_rows,moments


@cache
def trees(n):
    if n==1:
        return [(0,1)]
    return [(1+max(h,k),comb(n-2,i-1)*p*q)
            for i in range(1,n) for h,p in trees(i) for k,q in trees(n-i)]


def transitions(model,parts):
    rows=[]
    for s in parts:
        if s==1:
            rows.append([((1,),F(1))])
        else:
            rows.append([((i,s-i),F(1,s-1) if model=="Yule" else
                          F(catalan(i-1)*catalan(s-i-1),catalan(s-1)))
                         for i in range(1,s)])
    result=Counter()
    for choices in product(*rows):
        children=[]; weight=F(1)
        for group,p in choices:
            children.extend(group);weight*=p
        result[tuple(sorted(children))]+=weight
    return result


def det(matrix):
    a=[list(row) for row in matrix]
    value=F(1)
    for j in range(len(a)):
        pivot=next((i for i in range(j,len(a)) if a[i][j]),None)
        if pivot is None:
            return F(0)
        if pivot!=j:
            a[j],a[pivot]=a[pivot],a[j];value=-value
        d=a[j][j];value*=d
        for i in range(j+1,len(a)):
            if a[i][j]:
                u=a[i][j]/d
                for k in range(j+1,len(a)):
                    a[i][k]-=u*a[j][k]
    return value


def by_determinant(model,n,z):
    if n==1:
        return F(1)
    todo=[(n,)]; Q={}
    for part in todo:
        row=transitions(model,part)
        assert sum(row.values())==1
        Q[part]={s:v for s,v in row.items() if s[-1]>1}
        for s in Q[part]:
            if s not in todo:todo.append(s)
    A=[[F(s==t)-z*Q[s].get(t,0) for t in todo]+[F(1)] for s in todo]
    A.append([F(1-z)]+[F(0)]*(len(todo)-1)+[F(1)])
    return det(A)


def verify():
    for model in ("PDA","Yule"):
        mean,var=moments(model,80)
        for n in range(1,12):
            hist=Counter()
            for h,w in trees(n):
                hist[h]+=w if model=="Yule" else 1
            den=sum(hist.values())
            m=sum(F(h*w,den) for h,w in hist.items())
            v=sum(F(w,den)*(h-m)**2 for h,w in hist.items())
            assert (m,v)==(mean[n-1],var[n-1])
            for h,(nums,ds) in enumerate(height_rows(model,n)):
                assert F(nums[n-1],ds[n-1])==F(sum(w for j,w in hist.items() if j<=h),den)
            if n<=9:
                for z in [F(i) for i in range(n)]:
                    assert by_determinant(model,n,z)==sum(F(w,den)*z**h for h,w in hist.items())
        print(model,"every plane shape through 11, polynomial determinant through 9, exact moments through 80; E4, V4:",mean[3],var[3])
if __name__=="__main__":
    verify()
