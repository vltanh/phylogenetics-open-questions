from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from math import comb,factorial
from moments import moments,table,toll


@cache
def trees(n):
    if n==1:return [((),1)]
    return [((l,r),wl*wr*comb(n-2,i-1)) for i in range(1,n)
            for l,wl in trees(i) for r,wr in trees(n-i)]


@cache
def evaluate(t,corrected):
    if not t:return 1,0,Q()
    i,k,s=evaluate(t[0],corrected);j,b,u=evaluate(t[1],corrected)
    return i+j,k+b+(i+j>=4),s+u+toll(i+j,i,corrected)


def verify():
    for yule in (True,False):
        for corrected in (False,True):
            rows=table(35,yule,corrected)
            for n in range(1,36):
                z=sum(p for p,_,_ in rows[n].values())
                assert z==(factorial(n-1) if yule else comb(2*n-2,n-1)//n)
                if n>=4: assert all(3*(k+1)>=n and k>=1 for k in rows[n])
                if yule and corrected and n>=4: assert moments(rows[n],False)[0]==Q(n-2,4)
                if n<=11:
                    hist=defaultdict(lambda:[0,Q(),Q()])
                    for t,w in trees(n):
                        _,k,s=evaluate(t,corrected); weight=w if yule else 1
                        hist[k][0]+=weight;hist[k][1]+=weight*s;hist[k][2]+=weight*s*s
                    assert dict(hist)=={k:list(v) for k,v in rows[n].items()}
            print("Yule" if yule else "PDA","corrected",corrected,
                  "n5(mean,var)",moments(rows[5],True),"n35 mean",float(moments(rows[35],True)[0]))
            if yule:
                assert moments(rows[5],True)[0]==(Q(3,8) if corrected else Q(5,12))
if __name__=="__main__":verify()
