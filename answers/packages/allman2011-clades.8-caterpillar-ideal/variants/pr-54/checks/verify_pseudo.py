#!/usr/bin/env python3
"""Independent exact checks of the pseudocaterpillar's full-ideal certificates.

The probability check imports the set-partition/event-flag recursion, not the
rooted-history derivation or the coordinate-data generator. All arithmetic is
rational; this verifies the finite certificates but does not execute Lean.
"""
from pathlib import Path
from itertools import product
import json
import sympy as s
from verify import species, x, y, z

HERE=Path(__file__).resolve().parent

def zero(p):
    assert s.expand(p) == 0, p

def main():
    data=json.loads((HERE/'pseudo_coordinates.json').read_text())
    M=s.Matrix([[s.Rational(c) for c in row] for row in data['M']])
    L=s.Matrix([[s.Rational(c) for c in row] for row in data['affine_coordinates']])
    F=s.Matrix([[s.Rational(c) for c in row] for row in data['linear_clades']])
    mon=s.Matrix([x**a*y**b*z**c for a,b,c in data['monomials']])
    expected=M*mon
    tree=(((0,1,x),(3,4,y),z),2,0)
    for clade,p in zip(data['clades'],expected):
        mask=sum(1<<(ord(c)-ord('A')) for c in clade)
        dist=species(tree,mask)
        zero(sum(dist.values())-1)
        zero(sum(v for (_,hit),v in dist.items() if hit)-p)
    # No parameter polynomial is imported from the generator.
    normal=s.Matrix([x+y-3*z,x-y,(x+y+4)*z,x*y-3*z,(x*y+5)*z,
                     (x-y)*z,x*y*z**3-18*z,x*z**3,y*z**3,x*y*z**6])
    for v in F*s.Matrix([1]+list(normal))-expected:zero(v)
    for v in L*s.Matrix([1]+list(expected))-normal:zero(v)
    augF=s.Matrix([[1]+[0]*10]).col_join(F)
    assert L*augF==s.Matrix([[0]+[int(i==j) for j in range(10)] for i in range(10)])
    assert M.rank()==11
    u,r,b,e,f,d,g,h,i,j=s.symbols('u r b e f d g h i j')
    variables=[u,r,b,e,f,d,g,h,i,j]
    Z=((u+16)*(u*u-r*r-4*e)+3*f*(u*u+8*u+12)
       -3*b*(3*b+e*u+4*e-3*f+2*u+4)-3*d*r+27*(h+i-g))/810
    zero(Z.subs(dict(zip(variables,normal)))-z)
    S=s.expand(Z+g/30)
    assert not S.has(g)
    inverse_g=30*(S-g)
    zero(Z.subs(g,inverse_g)-g)
    zero(inverse_g.subs(g,Z)-g)
    # In graph coordinates the seventh variable, written g in the program, is z.
    xx=(u+r+3*g)/2; yy=(u-r+3*g)/2
    generators=[b-(u+3*g+4)*g,
       e-((u+3*g)**2-r*r)/4+3*g,
       f-(e+3*g+5)*g, d-r*g,
       h-(u+r+3*g)*g**3/2, i-(u-r+3*g)*g**3/2,j-h*i]
    graph=normal.copy();graph[6]=z
    for gen in generators:zero(gen.subs(dict(zip(variables,graph))))
    reconstructed=[s.expand(v.subs({x:xx,y:yy,z:g}, simultaneous=True)) for v in graph]
    cert=[0,0,generators[0],generators[1],generators[2]+generators[1]*g,
          generators[3],0,generators[4],generators[5],
          generators[6]+generators[4]*i+generators[5]*xx*g**3]
    for a,rec,c in zip(variables,reconstructed,cert):zero(a-rec-c)
    # Verify ordinary pullbacks by composition, without expanding large degree-12
    # polynomials in ten variables. Each graph generator has a unique term
    # of highest weighted degree (weight 3 at g, weight 1 elsewhere), so
    # substituting the nonzero cubic has exactly that degree.
    degrees=[]
    for gen in generators:
        weighted=[sum(k*(3 if v==g else 1) for v,k in zip(variables,ex))
                  for ex,c in s.Poly(gen,*variables).terms()]
        degrees.append(max(weighted))
        assert weighted.count(max(weighted))==1
    assert max(degrees)<=12 and s.Poly(Z,*variables).total_degree()==3
    chart=[v if v!=g else Z for v in variables]
    composition=[s.expand(v.subs(dict(zip(variables,normal)), simultaneous=True))
                 for v in chart]
    for a,b0 in zip(composition,graph):zero(a-b0)
    for gen in generators:zero(gen.subs(dict(zip(variables,composition)), simultaneous=True))
    # Corners, equal cherry lengths, and nonphysical points exercise the lack of exceptions.
    samples=[s.Rational(-2),s.Rational(0),s.Rational(1,5),s.Rational(1,2),s.Rational(1),s.Rational(3)]
    for a,c,t in product(samples,repeat=3):
        values={x:a,y:c,z:t}
        point=[v.subs(values) for v in normal]
        zz=Z.subs(dict(zip(variables,point)))
        assert zz==t
        assert (point[0]+point[1]+3*zz)/2==a
        assert (point[0]-point[1]+3*zz)/2==c
    print('PASS: 25 probability polynomials from independent partition/event recursion; mass one')
    print('PASS: complete affine map and coordinate section; coefficient rank 11')
    print('PASS: global cubic inverse and both polynomial-chart compositions')
    print('PASS: seven graph generators, all ten coordinate-residual membership certificates')
    print('PASS: seven ordinary generators vanish identically; degrees',degrees)
    print('PASS: 216 exact inverse roundtrips including symmetric, boundary and nonphysical parameters')

if __name__=='__main__':main()
