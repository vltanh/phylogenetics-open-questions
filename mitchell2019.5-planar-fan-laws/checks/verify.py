#!/usr/bin/env python3
"""Independent exact projection checks and deterministic quadrature regressions."""
from fractions import Fraction as F
import json,math,itertools
import numpy as np
from scipy.integrate import quad
from scipy.special import ndtr
from fan_law import Fan,TAU,phi

counts={}
def bump(name,n=1): counts[name]=counts.get(name,0)+n

# Exact completion of squares, both sides of the boundary, with actual unit rays.
units=[(F(1),F(0)),(F(0),F(1)),(F(-1),F(0)),(F(3,5),F(4,5)),(F(-5,13),F(12,13))]
for x,y in itertools.product(map(F,range(-4,5)),repeat=2):
 for u,v in units:
  a=x*u+y*v; d=x*x+y*y-max(a,F(0))**2
  for r in [F(0),F(1,3),F(2),max(a,F(0))]:
   actual=(x-r*u)**2+(y-r*v)**2
   assert actual>=d
   if r==max(a,F(0)): assert actual==d
   bump('exact_projection')

# Half-angle rational parametrization: both rays and exact Voronoi side.
for c in [F(0),F(1,3),F(1),F(2),F(7)]:
 u=((c*c-1)/(c*c+1),2*c/(c*c+1))
 assert u[0]**2+u[1]**2==1
 for b in [F(0),F(1,4),F(2)]:
  for h in [F(0),F(1,3),F(3)]:
   a=c*b+h; z=a*u[0]+b*u[1]
   left=b*b; right=a*a+b*b-max(z,F(0))**2
   assert left<=right
   assert a-z==2*(a-c*b)/(1+c*c)
   bump('exact_gap_cells')

# Vandermonde recovery with signed weights, including the constant component.
for n in range(1,8):
 nodes=[F(j+1,n+2) for j in range(n)]
 weights=[F((-1)**j*(j+1),3) for j in range(n)]
 A=[[x**(k+1) for x in nodes] for k in range(n)]
 y=[sum(w*x**(k+1) for w,x in zip(weights,nodes)) for k in range(n)]
 aug=[row+[v] for row,v in zip(A,y)]
 for i in range(n):
  pivot=next(j for j in range(i,n) if aug[j][i])
  aug[i],aug[pivot]=aug[pivot],aug[i]
  d=aug[i][i]; aug[i]=[z/d for z in aug[i]]
  for j in range(n):
   if j!=i:
    q=aug[j][i]; aug[j]=[a-q*b for a,b in zip(aug[j],aug[i])]
 assert [r[-1] for r in aug]==weights
 bump('exact_mixture_recovery')

fans=[Fan.rays([0]),Fan.rays([0,math.pi]),Fan.rays([0,2*math.pi/3,4*math.pi/3]),
 Fan.rays([.1,.4,1.2,3.5]),Fan.rays([0,.2,.5]),
 Fan(((0,math.pi/3),(math.pi/2,math.pi),(4*math.pi/3,11*math.pi/6))),
 Fan(((0,5*math.pi/4),)),Fan(())]
means=[(0.,0.),(.7,-.3),(-.2,1.1)]
max_derivative_error=max_density_error=0.0
for fan in fans:
 for mu in means:
  for t in [.15,.8,2.0]:
   h=1e-4*max(1,t)
   a=fan.survival(t-h,mu)[0]; b=fan.survival(t+h,mu)[0]
   approx=(a-b)/(2*h); exact=fan.density(t,mu)
   error=abs(approx-exact)
   max_derivative_error=max(max_derivative_error,error)
   assert error<2e-6,(fan,mu,t,error)
   bump('independent_radial_derivatives')
  if mu==(0.,0.):
   for t in [.02,.4,1.,5.]:
    err=abs(fan.density(t,mu)-fan.central_density(t))
    max_density_error=max(max_density_error,err)
    assert err<2e-12
    bump('central_closed_form')
  # Integrate in distance rather than squared distance to remove the root singularity.
  integral=quad(lambda s: 2*s*fan.density(s*s,mu),0,12,epsabs=2e-9,limit=180)[0]
  assert abs(fan.atom(mu)+integral-1)<2e-8,(fan,mu,integral)
  bump('density_normalizations')

# Classical singleton and line laws, independently written.
for t in [.01,.1,1,4,10]:
 f1=math.exp(-t/2)/math.sqrt(2*math.pi*t); f2=math.exp(-t/2)/2
 assert abs(fans[0].density(t)-.5*f1-.5*f2)<2e-12
 assert abs(fans[1].density(t)-f1)<2e-12
 bump('classical_special_cases',2)

# Equal-gap stochastic lower bound at the apex, checked independently of the pdf.
for m in [2,3,4,7]:
 equal=Fan.rays([TAU*j/m for j in range(m)])
 for seed in range(4):
  rg=np.random.default_rng(110+m*10+seed)
  raw=rg.uniform(.1,2,m); widths=TAU*raw/sum(raw)
  angles=np.r_[0,np.cumsum(widths[:-1])]
  other=Fan.rays(angles)
  for t in [.1,1.,4.]:
   assert equal.survival(t)[0]<=other.survival(t)[0]+1e-10
   bump('equal_gap_order')

# Noncongruent fans with the same multiset of gaps have identical apex laws.
a=Fan.rays([0,math.pi/6,math.pi/2,math.pi])
b=Fan.rays([0,math.pi/6,2*math.pi/3,math.pi])
assert np.allclose(a.central_signature(),b.central_signature())
for t in [.01,.1,1,4,10]:
 assert abs(a.central_density(t)-b.central_density(t))<1e-12
 bump('law_equivalence_examples')

# Whitening preserves the literal Mahalanobis nearest-ray optimization.
for cov in [[[2,.4],[.4,1]],[[1,-.6],[-.6,3]]]:
 fan=Fan.rays([0,.7,2.2,4.0]); white,mu=fan.whiten(cov,(.4,-.8))
 W=np.linalg.inv(np.linalg.cholesky(cov)); A=np.linalg.inv(np.asarray(cov))
 for p in [np.array([.2,.9]),np.array([-1.,.4]),np.array([2.,-3.])]:
  direct=math.inf
  for theta in [0,.7,2.2,4.0]:
   u=np.array([math.cos(theta),math.sin(theta)])
   r=max(0,float(u@A@p/(u@A@u)))
   direct=min(direct,float((p-r*u)@A@(p-r*u)))
  assert abs(white.squared_distance(tuple(W@p))-direct)<2e-10
  bump('mahalanobis_whitening')

result={'checks':counts,'max_independent_derivative_error':max_derivative_error,
        'max_central_formula_difference':max_density_error,
        'status':'passed','lean_compilation':'not run','numerics':'non-certified regression checks'}
print(json.dumps(result,indent=2))
