#!/usr/bin/env python3
"""Independent algebraic, finite-difference and probability checks."""
import json,math
from pathlib import Path
import numpy as np
import sympy as s
from scipy.integrate import quad
from scipy.special import ndtr,roots_hermitenorm,roots_legendre
from density import forward,inverse,density,log_h,log_h_derivative

p,q,r,a,b,c=s.symbols('p q r a b c',real=True)
# Actual chain-rule matrix (p1,p2) wrt (z1,z2), z3=-z1-z2.
A=s.Matrix([[p*(1-p),-p*q],[-p*q,q*(1-q)]])
B=s.Matrix([[a+c,c],[c,b+c]])
assert s.factor((A*B).det()-p*q*(1-p-q)*(a*b+a*c+b*c))==0
assert s.factor(B.det()-(a*b+a*c+b*c))==0
x,y=s.symbols('x y',real=True)
assert s.expand(x*x+y*y+(-x-y)**2-2*(x*x+x*y+y*y))==0
# Finite multinomial score covariance, with q=(1-r)/3.
r=s.symbols('r',positive=True);q=(1-r)/3
probs=s.Matrix([r,q,q,q]);cov=s.diag(*probs)-probs*probs.T
V=s.Matrix([[0,2,-1,-1],[0,-1,2,-1],[0,-1,-1,2]])
actual=s.simplify(V*cov*V.T/(6*q))
assert actual==s.Matrix([[1,-s.Rational(1,2),-s.Rational(1,2)],[-s.Rational(1,2),1,-s.Rational(1,2)],[-s.Rational(1,2),-s.Rational(1,2),1]])
# Nuisance score is exactly orthogonal.
assert V*cov*s.Matrix([1,0,0,0])==s.zeros(3,1)

roundtrips=jacobians=0
max_inverse=max_jacobian=0.0
for weights in [(1,1,1),(.3,2,7),(8,1,.2)]:
 for x in [-4,-2,-.75,0,.5,1.75,4]:
  for y in [-3,-1,0,.6,2]:
   z=np.array([x,y,-x-y]);p=forward(z,weights)
   zr,_,_=inverse(p,weights)
   err=float(np.max(abs(z-zr)));max_inverse=max(max_inverse,err)
   assert err<3e-8,(z,zr)
   roundtrips+=1
   eps=1e-5
   def f(v):return forward([v[0],v[1],-v[0]-v[1]],weights)[:2]
   cols=[(f([x+eps,y])-f([x-eps,y]))/(2*eps),(f([x,y+eps])-f([x,y-eps]))/(2*eps)]
   numerical=float(np.linalg.det(np.column_stack(cols)))
   analytic=density(p,weights)['jacobian']
   error=abs(numerical-analytic)/max(1e-10,analytic)
   max_jacobian=max(max_jacobian,error)
   assert error<3e-4,(z,error)
   jacobians+=1
# Integral representation and derivative checked independently by quadrature.
integrals=0
for z in [-7,-3,-1,0,.5,2,5]:
 value=quad(lambda t:math.exp(z*t-t*t/2),0,np.inf,epsabs=1e-11,epsrel=1e-11)[0]/math.sqrt(2*math.pi)
 deriv=quad(lambda t:t*math.exp(z*t-t*t/2),0,np.inf,epsabs=1e-11,epsrel=1e-11)[0]/math.sqrt(2*math.pi)
 assert abs(math.log(value)-log_h(z))<1e-10
 assert abs(deriv/value-log_h_derivative(z))<1e-10
 integrals+=1
center=density([1/3]*3)['density'];assert abs(center-3*math.sqrt(3)/2)<1e-12
# Independent Gaussian quadrature evaluates model support moments, not the density formula.
gh,gw=roots_hermitenorm(55);gw=gw/math.sqrt(2*math.pi)
mean=np.zeros(3);second=np.zeros(3)
for i,u in enumerate(gh):
 for j,v in enumerate(gh):
  z=[u,-u/2+math.sqrt(3)*v/2,-u/2-math.sqrt(3)*v/2]
  p=forward(z);w=gw[i]*gw[j];mean+=w*p;second+=w*p*p
assert max(abs(mean-1/3))<1e-9
# Direct simplex quadrature independently checks density normalization.
normalization={}
for n in (32,64):
 nodes,weights=roots_legendre(n);nodes=(nodes+1)/2;weights=weights/2
 total=0.0
 for u,wu in zip(nodes,weights):
  for v,wv in zip(nodes,weights):
   total+=wu*wv*(1-u)*density([u,(1-u)*v,(1-u)*(1-v)])['density']
 normalization[n]=total
assert abs(normalization[64]-1)<0.0007
assert abs(normalization[64]-1)<abs(normalization[32]-1)
report={'direct_simplex_normalization':normalization,'symbolic_checks' :5,'roundtrips':roundtrips,'finite_difference_jacobians':jacobians,'independent_kernel_integrals':integrals,'max_inverse_error':max_inverse,'max_relative_jacobian_error':max_jacobian,'center_density':center,'gaussian_quadrature_mean':mean.tolist(),'gaussian_quadrature_sd':np.sqrt(second-mean*mean).tolist(),'verification':'numerical and symbolic only; Lean not compiled'}
Path(__file__).with_name('results.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
