"""Independent exact shape enumeration of both leaf-depth-variance formulas."""
from fractions import Fraction as F
from math import comb
from itertools import combinations_with_replacement,product
import json

def pda_formula(n):
    R=F(4**(n-1),comb(2*n-2,n-1))
    return -(n-1)**2*R**2/F(4*n*n)+R*(-F(11*n,24)-F(47,48)+F(5,6*n)+F(35,48*n*n)-F(1,8*n**3))+F(8*n*n,45)+F(244*n,105)-F(754,315)-F(1,15*n)-F(26,63*n*n)+F(13,35*n**3)

def yule_formula(n):
    H=sum(F(1,k) for k in range(1,n+1))
    K=sum(F(1,k*k) for k in range(1,n+1))
    return F(124*n**3+1095*n*n+2336*n-27,9*n**3)-F(8*(n+1),n*n)*H**2-F(2*(13*n*n+98*n+77),n**3)*H-F(4*(n*n-1),n*n)*K

# Each record: (shape,S,Q,symmetry vertices,Yule probability).
T={1:[('o',0,0,0,F(1))]}
checks=0
values=[]
for n in range(1,17):
    if n>1:
        row=[]
        for a in range(1,n//2+1):
            b=n-a
            pairs=combinations_with_replacement(T[a],2) if a==b else product(T[a],T[b])
            for L,R in pairs:
                eq=L[0]==R[0]
                row.append(('('+L[0]+R[0]+')',L[1]+R[1]+n,L[2]+R[2]+2*(L[1]+R[1])+n,L[3]+R[3]+int(eq),L[4]*R[4]*F(1 if eq else 2,n-1)))
        T[n]=row
    catalan=comb(2*n-2,n-1)//n
    for law in ('Yule','PDA'):
        total=mean=second=F(0)
        for shape,S,Q,sym,py in T[n]:
            p=py if law=='Yule' else F(2**(n-1-sym),catalan)
            v=F(Q,n)-F(S*S,n*n)
            total+=p;mean+=p*v;second+=p*v*v
        assert total==1,(law,n,total)
        var=second-mean*mean
        target=yule_formula(n) if law=='Yule' else pda_formula(n)
        assert var==target,(law,n,var,target)
        checks+=1
        if n<=6:values.append({'n':n,'law':law,'variance':str(var)})
print(json.dumps({'max_n':16,'unlabelled_shapes':sum(map(len,T.values())),
                  'exact_law_variance_checks':checks,'small_values':values},sort_keys=True))
