"""Independent moment check from the count-process generator, not the PGF."""
from itertools import combinations_with_replacement
import math
import numpy as np
import sympy as sp
from scipy.linalg import expm


def generator_matrix(q, lam, mu, nu, pi):
    xs = sp.symbols('x:' + str(q))
    pairs = list(combinations_with_replacement(range(q), 2))
    basis = [sp.Integer(1), *xs, *(xs[i]*xs[j] for i,j in pairs)]
    exponents = [sp.Poly(f, *xs).monoms()[0] for f in basis]
    total = sum(xs)
    a = np.zeros((len(basis), len(basis)))
    for row, f in enumerate(basis):
        g = sp.Integer(0)
        for i in range(q):
            g += lam * total * pi[i] * (f.subs(xs[i],xs[i]+1)-f)
            g += mu * xs[i] * (f.subs(xs[i],xs[i]-1)-f)
            for j in range(q):
                if i != j:
                    shifted=f.subs({xs[i]:xs[i]-1, xs[j]:xs[j]+1}, simultaneous=True)
                    g += nu*xs[i]*pi[j]*(shifted-f)
        poly=sp.Poly(sp.expand(g),*xs)
        assert set(poly.monoms()) <= set(exponents)
        for col,power in enumerate(exponents):
            a[row,col]=float(poly.coeff_monomial(power))
    return a,pairs


def one_case(q, lam, mu, nu, pi, root, t):
    a,pairs=generator_matrix(q,lam,mu,nu,pi)
    m0=np.array([1,*root,*(root[i]*root[j] for i,j in pairs)],dtype=float)
    moments=expm(a*t)@m0
    means=moments[1:q+1]
    k=np.zeros((q,q))
    for v,(i,j) in zip(moments[q+1:],pairs):
        k[i,j]=k[j,i]=v-means[i]*means[j]-(means[i] if i==j else 0)
    lam,mu,nu=map(float,(lam,mu,nu))
    pi=np.array(list(map(float,pi)))
    root=np.array(root,dtype=float)
    M=sum(root)
    beta=math.exp((lam-mu)*t)
    c=lam*t if lam==mu else lam*math.expm1((lam-mu)*t)/(lam-mu)
    h=beta-c
    d=math.exp(-(mu+nu)*t)
    expected_means=M*beta*pi+d*(root-M*pi)
    affine=np.array([(h-d)*pi+d*np.eye(q)[s] for s in range(q)])
    expected_k=M*c*c*np.outer(pi,pi)-sum(root[s]*np.outer(affine[s],affine[s]) for s in range(q))
    np.testing.assert_allclose(means,expected_means,rtol=1e-10,atol=1e-10)
    np.testing.assert_allclose(k,expected_k,rtol=1e-9,atol=1e-9)
    recovered_pi=(k.sum(axis=1)+h*means)/(M*beta*c)
    np.testing.assert_allclose(recovered_pi,pi,rtol=1e-9,atol=1e-9)
    interior=[i for i,p in enumerate(pi) if 0<p<1]
    if interior:
        i=interior[0]
        u=means[i]-M*beta*pi[i]
        J=k[i,i]-2*pi[i]*k[i,:].sum()+pi[i]*pi[i]*k.sum()
        A=M*pi[i]*(1-pi[i]); B=(1-2*pi[i])*u
        disc=math.sqrt(B*B-4*A*J)
        recovered_d=(-2*J)/(B+disc) if B>=0 else (-B+disc)/(2*A)
    else:
        outside=[i for i,p in enumerate(pi) if p==0 and root[i]>0]
        if not outside:
            return 'silent'
        i=outside[0]
        recovered_d=-k[i,i]/means[i]
    np.testing.assert_allclose(recovered_d,d,rtol=1e-8,atol=1e-9)
    recovered_root=M*pi+(means-M*beta*pi)/recovered_d
    np.testing.assert_allclose(recovered_root,root,rtol=1e-8,atol=1e-8)
    return 'identified'


def main():
    R=sp.Rational
    profiles=[
        (1,[R(1)],[3]),
        (2,[R(1,3),R(2,3)],[1,3]),
        (2,[R(1),R(0)],[4,0]),
        (2,[R(1),R(0)],[2,2]),
        (3,[R(1,2),R(1,3),R(1,6)],[2,0,3]),
        (3,[R(0),R(1,3),R(2,3)],[3,1,0]),
        (4,[R(1,10),R(2,10),R(3,10),R(4,10)],[1,2,0,1]),
    ]
    results=[]
    for q,pi,root in profiles:
        for lam,mu,nu in [(R(2,5),R(7,10),R(3,5)),(R(3,5),R(3,5),R(2,5)),(R(4,5),R(1,5),R(0))]:
            results.append(one_case(q,lam,mu,nu,pi,root,0.7))
    print(f'Passed {len(results)} independent generator/moment cases: '+
          f'{results.count("identified")} identifiable, {results.count("silent")} silent-boundary cases.')


if __name__=='__main__':
    main()
