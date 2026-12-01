"""Independent exhaustive width-profile check of the proposed height theorem."""
from fractions import Fraction
import json

N=20
realized=set()
width_by_n={1:1}
ratio_by_n={1:Fraction(0)}
profiles=0
def visit(a,used):
    global profiles
    n=1+used
    h=len(a)
    widths=(1,)+tuple(2*x for x in a)
    profiles+=1
    width_by_n[n]=max(width_by_n.get(n,0),max(widths))
    ratio_by_n[n]=max(ratio_by_n.get(n,Fraction(0)),Fraction(max(widths),h))
    for d,j in enumerate(a,1):
        realized.add((n,h,d,j))
    for b in range(1,min(2*a[-1],N-1-used)+1):
        visit(a+(b,),used+b)
visit((1,),1)
checks=0
for n in range(2,N+1):
    for h in range(1,N):
        for d in range(1,h+1):
            k=d-1
            for j in range(1,n//2+1):
                pred=(j<=2**k and
                    2*j+(2**k-j).bit_count()+h-d<=n<=2**k+(2**(h-k)-1)*j)
                assert pred==((n,h,d,j) in realized),(n,h,d,j,pred)
                checks+=1
    H=(n-1).bit_length()
    assert ratio_by_n[n]==Fraction(width_by_n[n],H),(n,width_by_n[n],ratio_by_n[n])
print(json.dumps({'profiles':profiles,'feasibility_cases':checks,'max_n':N,
                  'ratio_equals_joint_extrema':True,
                  'ratios':{n:str(v) for n,v in ratio_by_n.items() if n<=12}},sort_keys=True))
