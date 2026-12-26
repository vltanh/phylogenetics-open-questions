#!/usr/bin/env python3
"""Independent moment expansion, boundary cases, actual-function differences."""
from fractions import Fraction as F
from decimal import Decimal, localcontext
from classify import polynomial,classify

def raw(a,b,beta,U,V):
    L=U+V
    M1=a*U+b*V
    M2=a*a*U+b*b*V
    return (beta+1)*M1*M1-beta*L*M2


def check_uniform_margins():
    """Rational bounds at the geometric witnesses for every support size."""
    R = 2**20
    b, B = F(1, 2), F(4)
    c = b / 2
    # 1/2 < log(2) < 1, so 1 < D = log(R/c) < 22 < R.
    assert R / c == 2**22 and 22 < R
    pos = F(25, R-1)
    neg = F(22, R) + F(1, R-1) + F(720*R, R**3-1)
    # At t_i, 1/3 < exp(-1) < 1. The central term bounds y_1 below.
    assert F(1, 9) > B * (2*pos + pos**2)
    # At s_i, y_2 >= c. Use the worst endpoint of the shape interval.
    product = (1+c-neg)*c
    assert product > (c+neg)**2
    assert (1+b)*(c+neg)**2 < b*product

def main():
    check_uniform_margins()
    n=0
    for a,b in [(F(0),F(2)),(F(1,10),F(2)),(F(1),F(3))]:
        for beta in [F(1,4),F(1),F(4)]:
            for U,V in [(F(2,3),F(1,3)),(F(1,9),F(5,7)),(F(3),F(1,100))]:
                assert raw(a,b,beta,U,V)==U*U*polynomial(a,b,beta,V/U)
                assert polynomial(a,b,beta,V/U)==(b*V/U-a)**2+(4*a*b-beta*(b-a)**2)*V/U
                n+=1
    e=classify(F(1,10),F(2),F(10,19),F(1))
    assert e["mean_rate"]=="1" and e["positive_time_sign_changes"]==2
    assert polynomial(F(1,10),F(2),F(1),F(9,10))==F(361,1000)
    assert polynomial(F(1,10),F(2),F(1),F(1,10))==-F(271,1000)
    assert polynomial(F(1,10),F(2),F(1),F(1,1000))==F(3397,500000)
    assert classify(F(1,3),F(3),F(3,4),F(1))["positive_time_sign_changes"]==1
    assert classify(F(1),F(2),F(1,2),F(1))["phase"]=="convex"
    assert classify(F(0),F(2),F(1,2),F(1))["zero_at_time_zero"]
    assert classify(F(0),F(3),F(1,3),F(1))["positive_time_sign_changes"]==1
    # Double root, which is not a change of curvature.
    double=classify(F(1),F(3),F(1,2),F(3))
    assert double["positive_time_sign_changes"]==0 and len(double["positive_time_zeros"])==1
    # Superthreshold rational roots 1/4 and 1 test roots at t=0 separately.
    assert polynomial(F(1),F(2),F(9),F(1,4))==0
    assert polynomial(F(1),F(2),F(9),F(1))==0
    low=classify(F(1),F(2),F(4,5),F(9))
    upper=classify(F(1),F(2),F(1,2),F(9))
    assert low["zero_at_time_zero"] and low["positive_time_sign_changes"]==0
    assert upper["zero_at_time_zero"] and upper["positive_time_sign_changes"]==1
    # Scaling both rates preserves the exact two-change phase, even when the
    # optional radical/time displays overflow ordinary floating-point arithmetic.
    scale=F(10**400)
    extreme=classify(scale/10,2*scale,F(10,19),F(1))
    assert extreme["phase"]=="convex_then_concave_then_convex"
    assert extreme["positive_time_sign_changes"]==2
    assert extreme["roots_approx"] is None
    assert extreme["positive_time_zeros"]==[None,None]
    assert extreme["display_warnings"]
    with localcontext() as ctx:
        ctx.prec=70
        a,b,p=Decimal(1)/10,Decimal(2),Decimal(10)/19
        def g(t):
            L=p*(-a*t).exp()+(1-p)*(-b*t).exp()
            return 1/L-1
        eps=Decimal("1e-12")
        for t,sign in [(Decimal(".01"),1),(Decimal("1"),-1),(Decimal("4"),1)]:
            dd=(g(t+eps)-2*g(t)+g(t-eps))/(eps*eps)
            assert dd*sign>0
    print(f"PASS: {n} exact raw-moment identities; all phase boundary types;")
    print("rational mean/sign witnesses; 3 actual-function centered differences;")
    print("extreme-rational display failure preserves the exact two-change decision.")
    print("Uniform geometric witness margins verified.")

if __name__=="__main__":
    main()
