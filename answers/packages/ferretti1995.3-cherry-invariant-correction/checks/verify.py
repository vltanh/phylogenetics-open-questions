#!/usr/bin/env python3
"""Exact independent checks. Requires SymPy; no Lean/Lake invocation."""
from fractions import Fraction as Fr
from itertools import product
from pathlib import Path
from random import Random
import json
import sympy as s


def mat(xs):
    return [list(xs[4*i:4*i+4]) for i in range(4)]


def vals(c, F):
    a = lambda v: v[1] - v[2]
    b = lambda v: v[0] - (c-1)*v[2] - c*v[3]
    minor = lambda v, w: a(v)*b(w)-b(v)*a(w)
    cols = list(map(list, zip(*F)))
    R = [[minor(F[i], F[j]) for j in range(4)] for i in range(4)]
    C = [[minor(cols[i], cols[j]) for j in range(4)] for i in range(4)]
    return [R[0][1], R[0][2], C[0][1], C[0][2], R[0][3]], R, C


def source_q(c, f):
    # f[1],...,f[16] follow the source's one-based notation.
    return [
        f[2]*f[5]-f[3]*f[5]-f[1]*f[6]+(c-1)*f[3]*f[6]+c*f[4]*f[6]+f[1]*f[7]
        -(c-1)*f[2]*f[7]-c*f[4]*f[7]-c*f[2]*f[8]+c*f[3]*f[8],
        f[2]*f[9]-f[3]*f[9]-f[1]*f[10]+(c-1)*f[3]*f[10]+c*f[4]*f[10]+f[1]*f[11]
        -(c-1)*f[2]*f[11]-c*f[4]*f[11]-c*f[2]*f[12]+c*f[3]*f[12],
        f[2]*f[5]-f[1]*f[6]-f[2]*f[9]+(c-1)*f[6]*f[9]+f[1]*f[10]
        -(c-1)*f[5]*f[10]+c*f[6]*f[13]-c*f[10]*f[13]-c*f[5]*f[14]+c*f[9]*f[14],
        f[3]*f[5]-f[1]*f[7]-f[3]*f[9]+(c-1)*f[7]*f[9]+f[1]*f[11]
        -(c-1)*f[5]*f[11]+c*f[7]*f[13]-c*f[11]*f[13]-c*f[5]*f[15]+c*f[9]*f[15],
    ]


def forward(c, p, edges):
    """Independent eight-hidden-assignment sum on the rooted tree."""
    a, b, u, v, w, z = edges
    def M(e, i, j):
        return ((1-e, e), (c*e, 1-c*e))[i][j]
    out = []
    for i,j,k,l in product(range(2), repeat=4):
        out.append(sum(
            (p if r == 0 else 1-p)*M(a,r,h)*M(b,r,g)*M(u,h,i)*M(v,h,j)*M(w,g,k)*M(z,g,l)
            for r,h,g in product(range(2), repeat=3)))
    return mat(out)


def witness(c):
    den = 16384*(c+1)**4
    return mat([x/den for x in [
        c*(16384*c**3+30153*c**2+18774*c+3969), c*(3679*c**2+3210*c+567),
        7*c*(5*c+3)*(137*c+63), 7*c*(699*c**2+1546*c+699),
        c*(3679*c**2+3210*c+567), c*(441*c**2+1558*c+81),
        7*c*(27*c**2+202*c+27), 7*c*(3*c+5)*(63*c+137),
        7*c*(5*c+3)*(137*c+63), 7*c*(27*c**2+202*c+27),
        c*(81*c**2+1558*c+441), c*(567*c**2+3210*c+3679),
        7*c*(699*c**2+1546*c+699), 7*c*(3*c+5)*(63*c+137),
        c*(567*c**2+3210*c+3679), 3969*c**3+18774*c**2+30153*c+16384]])


def complete(c, F, y):
    A=F[0][1]-F[0][2]; B=F[0][0]-(c-1)*F[0][2]-c*F[0][3]
    D=F[1][0]-F[2][0]; E=F[0][0]-(c-1)*F[2][0]-c*F[3][0]
    G=[r[:] for r in F]
    G[1][3]=(A*(F[1][0]-(c-1)*F[1][2])-B*(F[1][1]-F[1][2])-y[0])/(c*A)
    G[2][3]=(A*(F[2][0]-(c-1)*F[2][2])-B*(F[2][1]-F[2][2])-y[1])/(c*A)
    G[3][1]=(D*(F[0][1]-(c-1)*F[2][1])-E*(F[1][1]-F[2][1])-y[2])/(c*D)
    G[3][2]=(D*(F[0][2]-(c-1)*F[2][2])-E*(F[1][2]-F[2][2])-y[3])/(c*D)
    G[3][3]=(A*(F[3][0]-(c-1)*G[3][2])-B*(G[3][1]-G[3][2])-y[4])/(c*A)
    return G


def check_coordinate_order(c):
    q,s4,B,E,A,D,x,y,z,p,r,f1,f3,f9,f6,f16 = variables = s.symbols(
        'q s B E A D x y z p r f1 f3 f9 f6 f16')
    f2, f5, f7, f10 = A+f3, D+f9, f6-x, f6-z
    f11 = f10-y
    def solve(first, third, projected):
        return (first-(c-1)*third-projected)/c
    f = [None, f1, f2, f3, solve(f1,f3,B),
         f5, f6, f7, solve(f5,f7,p), f9, f10, f11, solve(f9,f11,q),
         solve(f1,f9,E), solve(f2,f10,r), solve(f3,f11,s4), f16]
    forms = [s.Poly(s.cancel(expr), *variables, domain=s.QQ) for expr in source_q(c, f)]
    leading = [h.monoms(order="lex")[0] for h in forms]
    for h, m in zip(forms, (-B*x, A*q, -E*z, D*s4)):
        assert h.LT(order="lex")[0].as_expr() * h.LC(order="lex") == m
        assert h.degree(f16) == 0
    for i,j in product(range(4),repeat=2):
        if i < j:
            assert all(min(a,b) == 0 for a,b in zip(leading[i],leading[j]))
    assert s.cancel(s.Matrix(f[1:]).jacobian(variables).det()) != 0


def main():
    check_coordinate_order(s.symbols('c'))
    c=s.symbols('c'); ff=s.symbols('f1:17'); F=mat(ff); f=[None,*ff]
    q,R,C=vals(c,F)
    assert all(s.expand(a-b)==0 for a,b in zip(q,source_q(c,f)))
    A=f[2]-f[3]; B=f[1]-(c-1)*f[3]-c*f[4]
    D=f[5]-f[9]; E=f[1]-(c-1)*f[9]-c*f[13]
    assert s.expand(c*A*C[0][3]-E*q[0]+(E-(c-1)*D)*q[1]+B*q[2]
                    -(B-(c-1)*A)*q[3]-c*D*q[4]) == 0
    for i,j in product(range(4),repeat=2):
        ri=F[i][1]-F[i][2];rj=F[j][1]-F[j][2]
        ui=F[1][i]-F[2][i];uj=F[1][j]-F[2][j]
        assert s.expand(A*R[i][j]-ri*R[0][j]+rj*R[0][i]) == 0
        assert s.expand(D*C[i][j]-ui*C[0][j]+uj*C[0][i]) == 0
    pivots=[7,11,13,14,15]
    J=s.Matrix(q).jacobian([ff[i] for i in pivots])
    assert s.factor(J.det()+c**5*A**3*D**2) == 0
    expected=s.Matrix([
        [-c*A,0,0,0,0], [0,-c*A,0,0,0], [0,0,-c*D,0,0],
        [0,0,0,-c*D,0], [0,0,-B,B-(c-1)*A,-c*A]])
    assert all(s.expand(x)==0 for x in J-expected)
    for polynomial in q:
        assert s.expand(sum(x*s.diff(polynomial,x) for x in ff)-2*polynomial)==0
    y=s.symbols('y0:5')
    u=(-c*c-c*(y[0]+y[1]+y[3]+y[4]+2)-y[2])/(c*(c+1))
    sec=mat([0,0,1,0,0,0,0,y[0]/c,1,0,0,(y[1]+1)/c,
             u,y[2]/c,(y[3]+1)/c,(y[4]+u-(c-1)*y[2]/c)/c])
    assert s.factor(sum(map(sum,sec))-1)==0
    assert all(s.factor(a-b)==0 for a,b in zip(vals(c,sec)[0],y))
    a=1/(4*(c+1));b=1/(8*(c+1))
    W=forward(c,c/(c+1),[a,a,a,b,a,b]);Wclosed=witness(c)
    assert all(s.factor(W[i][j]-Wclosed[i][j])==0 for i,j in product(range(4),repeat=2))
    assert s.factor(sum(map(sum,W))-1)==0
    assert s.factor(W[0][1]-W[0][2]+9*c*(31*c+21)/(4096*(c+1)**3))==0
    assert all(s.factor(x)==0 for x in vals(c,W)[0])

    rng=Random(199503)
    done=0
    while done<120:
        c0=Fr(rng.randrange(1,9),rng.randrange(1,7))
        F0=mat([Fr(rng.randrange(-9,10),rng.randrange(1,8)) for _ in range(16)])
        if F0[0][1]==F0[0][2] or F0[1][0]==F0[2][0]:continue
        y0=[Fr(rng.randrange(-9,10),rng.randrange(1,8)) for _ in range(5)]
        G=complete(c0,F0,y0)
        assert vals(c0,G)[0]==y0
        assert complete(c0,F0,vals(c0,F0)[0])==F0
        Z=complete(c0,F0,[Fr(0)]*5)
        _,RR,CC=vals(c0,Z)
        assert all(v==0 for arr in (RR,CC) for row in arr for v in row)
        done+=1

    positive_cases=0
    for c0 in map(Fr,[1,2,3,4,7,10]):
        a0=1/(4*(c0+1));b0=1/(8*(c0+1))
        assert 0<a0<1/(2*c0) and 0<b0<1/(2*c0)
        W0=forward(c0,c0/(c0+1),[a0,a0,a0,b0,a0,b0])
        assert W0==witness(c0)
        assert min(v for row in W0 for v in row)>0 and sum(map(sum,W0))==1
        for t in (Fr(1,1000),Fr(1,10),Fr(1)):
            for index in pivots:
                G=[r[:] for r in W0];G[index//4][index%4]+=t
                G=[[v/(1+t) for v in row] for row in G]
                qs=vals(c0,G)[0]
                assert sum(map(sum,G))==1 and min(v for row in G for v in row)>0
                assert max(abs(G[i][j]-W0[i][j]) for i,j in product(range(4),repeat=2))<t
                if index==15:assert qs[:4]==[0]*4 and qs[4]!=0
                else:
                    k=pivots.index(index)
                    assert qs[k]!=0 and all(qs[j]==0 for j in range(4) if j!=k)
                positive_cases+=1
    sample=witness(Fr(2)); t=Fr(1,1000)
    altered=[r[:] for r in sample];altered[3][3]+=t
    altered=[[v/(1+t) for v in row] for row in altered]
    report={
        'source_transcription_identities':4,
        'global_syzygies_checked':33,
        'jacobian_determinant':'-c^5*(f2-f3)^3*(f5-f9)^2',
        'homogeneous_euler_identities':5,
        'normalized_section':'all five residuals reproduced symbolically',
        'witness':'all sixteen forward probabilities match symbolic closed form',
        'rational_completion_roundtrips':done,
        'positive_normalized_perturbations':positive_cases,
        'c2_t_1_over_1000_Q5':str(vals(Fr(2),altered)[0][4]),
        'leading_monomials':'pairwise coprime'
    }
    print(json.dumps(report,indent=2))


if __name__=='__main__':
    main()
