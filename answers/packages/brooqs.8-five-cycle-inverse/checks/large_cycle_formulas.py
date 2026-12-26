"""Independent formula check for the full, parameterized contrast family."""
from fractions import Fraction as Q
from itertools import combinations

def prod(xs):
    v=Q(1)
    for z in xs:v*=z
    return v

def check_formulas(g,e,F,delta):
    d=len(e)+2
    for i in range(1,d-3):
        for j in range(i+2,d-1):
            mass=(g*i*(d-j-2)+(1-g)*(i-1)*(d-j-1))/3
            target=mass*prod(e[k-1] for k in range(i+1,j))*(1-e[i-1])*(1-e[j-1])
            assert delta(F,i,j)==target,(d,i,j)
    # Identity for F01 derived separately by summing all (0,1,k,l) quartets.
    SL=sum(((d-k-1)*prod(e[r-1] for r in range(2,k))
            for k in range(2,d-1)),Q(0))
    SR=sum((prod(e[r-1] for r in range(k,min(l,d-2)))
            for k in range(2,d-1) for l in range(k+1,d)),Q(0))
    SE=sum((prod(e[r-1] for r in range(k,d-2))
            for k in range(2,d-1)),Q(0))
    a,b=g*(1-e[0]),(1-g)*(1-e[-1])
    C=Q((d-2)*(d-3),2)-Q(2,3)*SL-Q(1,3)*SR
    assert C>0 and F[0][1]==SR/3+g*C+Q(2,3)*a*SL-Q(1,3)*b*SE
