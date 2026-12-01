"""Reproduce the critical-point polynomial, Sturm isolation, resultant and rational bounds."""
import sympy as sp

x,y,z=sp.symbols('x y z')
H=3*x*(2-x)**2/8
J=3*(1+2*x-2*x**2)
value=((1-y)**2*H+y*(1-y)*J)/(1+y+y*y)
Y=sp.factor(H.diff(x)/(H.diff(x)-J.diff(x)))
P=18*x**6+210*x**5+731*x**4-1888*x**3+360*x**2+608*x-208
Q=59049*z**6-5095710*z**5+110524257*z**4+207716616*z**3-212930640*z**2-6938112*z+21413824
lam=sp.factor(value.subs(y,Y))
num=sp.fraction(sp.factor(value.diff(y).subs(y,Y)))[0]
assert sp.cancel(num/P)==-27*(x*x+8*x-4)**2 or sp.expand(num+27*(x*x+8*x-4)**2*P)==0
assert sp.count_roots(P,sp.Rational(1,2),sp.Rational(2,3))==1
px=(sp.Rational(54243390671548,10**14),sp.Rational(54243390671551,10**14))
assert sp.count_roots(P,*px)==1
eq=sp.together(lam-3*z+1).as_numer_denom()[0]
assert sp.cancel(sp.resultant(P,eq,x)/Q)==86523297027638427648
target=(sp.Rational(61042643,10**8),sp.Rational(61042645,10**8))
assert sp.count_roots(Q,*target)==1
Z=sp.factor((1+lam)/3)
for b,sign in zip(target,[1,-1]):
    u,v=sp.fraction(sp.factor(Z-b))
    assert sp.count_roots(u,*px)==0 and sp.count_roots(v,*px)==0
    assert sp.sign((u/v).subs(x,px[0]))==sign
assert sp.Rational(8312,10000)<3*target[0]-1<3*target[1]-1<sp.Rational(8400,10000)
for at in [sp.Rational(1,2),sp.Rational(2,3)]:
    print('Sturm signs at',at,[int(sp.sign(f.subs(x,at))) for f in sp.sturm(P,x)])
print('The claimed sextic and rational isolating interval have been verified.')
