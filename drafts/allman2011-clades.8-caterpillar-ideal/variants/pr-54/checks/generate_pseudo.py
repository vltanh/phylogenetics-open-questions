#!/usr/bin/env python3
"""Rebuild exact pseudocaterpillar coordinate data and the theorem-free Lean table.

Only rational operations are used. The proof-bearing modules are hand-written.
The independent partition/event verifier does not use this derivation.
"""
from pathlib import Path
import json
import sympy as s
from coalescent_map import make,x,y,z

ROOT=Path(__file__).resolve().parents[1]
P=make((((0,1,x),(3,4,y),z),2,0))
clades=[''.join('ABCDE'[i] for i in range(5) if m>>i&1) for m in P]
mons=sorted(set(m for p in P.values() for m in s.Poly(p,x,y,z).monoms()))
normal=[x+y-3*z,x-y,(x+y+4)*z,x*y-3*z,(x*y+5)*z,(x-y)*z,x*y*z**3-18*z,x*z**3,y*z**3,x*y*z**6]
co=lambda p:[s.Poly(p,x,y,z).coeff_monomial(m) for m in mons]
M=s.Matrix([co(p) for p in P.values()]); B=s.Matrix([co(1)]+[co(p) for p in normal]); aug=s.Matrix([co(1)]).col_join(M)
assert B.rank()==11 and M.rank()==11
F=s.Matrix.vstack(*(B.T.gauss_jordan_solve(s.Matrix(co(p)))[0].T for p in P.values()))
piv=aug.T.rref()[1]
assert piv[0]==0
small=aug[list(piv),:]
L=s.zeros(10,26)
for i,p in enumerate(normal):
 sol=small.T.gauss_jordan_solve(s.Matrix(co(p)))[0]
 for k,v in zip(piv,sol):L[i,k]=v
assert F*B==M and L*aug==B[1:,:]
augF=s.Matrix([[1]+[0]*10]).col_join(F)
assert L*augF==s.Matrix([[0]*1+[int(i==j) for j in range(10)] for i in range(10)])

# Expanded polynomials are printed with exact rational coefficients.
def expr(p,vs):
 terms=[]
 for ex,c in s.Poly(s.expand(p),*vs).terms():
  if not c:continue
  factors=[f'(X {i})'+(f' ^ {e}' if e!=1 else '') for i,e in enumerate(ex) if e]
  if not factors:out='1' if c==1 else f'(C ({c} : ℚ))'
  else:out=' * '.join(([f'(C ({c} : ℚ))'] if c!=1 else [])+factors)
  terms.append(out)
 return ' + '.join(terms) or '0'
u=s.symbols('u0:10'); pp=s.symbols('p0:25')
linear=[s.Add(*[c*v for c,v in zip(row,[1]+list(u))]) for row in F.tolist()]
affine=[s.Add(*[c*v for c,v in zip(row,[1]+list(pp))]) for row in L.tolist()]
data={'clades':clades,'monomials':mons,'M':[[str(c) for c in row] for row in M.tolist()],'coordinate_names':['u','r','b','e','f','d','g','h','i','j'],'coordinate_polynomials':[str(s.expand(p)) for p in normal],'linear_clades':[[str(c) for c in row] for row in F.tolist()],'affine_coordinates':[[str(c) for c in row] for row in L.tolist()],'selected_rows':[('constant' if k==0 else clades[k-1]) for k in piv]}
(ROOT/'checks/pseudo_coordinates.json').write_text(json.dumps(data,indent=2)+'\n')
head='''module
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Data.Fin.VecNotation

/-! Theorem-free exact pseudocaterpillar contract. The finite coalescent table
is derived in checks/coalescent_map.py and independently checked by a partition
recursion in checks/verify_pseudo.py. No stochastic bridge is postulated here. -/
@[expose] public section
namespace CladeIdeal.Pseudo
open MvPolynomial
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev P3 := MvPolynomial (Fin 3) ℚ
abbrev P10 := MvPolynomial (Fin 10) ℚ
abbrev P25 := MvPolynomial (Fin 25) ℚ

'''
text=head+'-- Clade order: '+', '.join(clades)+'\n'
for name,ty,pols,vs in [('probabilities','Fin 25 → P3',list(P.values()),[x,y,z]),('normalCoordinates','Fin 10 → P3',normal,[x,y,z]),('linearClades','Fin 25 → P10',linear,u),('affineCoordinates','Fin 10 → P25',affine,pp)]:
 text+=f'def {name} : {ty} := ![\n  '+',\n  '.join(expr(p,vs) for p in pols)+']\n\n'
text+='''def cladeParam : P25 →ₐ[ℚ] P3 := aeval probabilities
def normalParam : P10 →ₐ[ℚ] P3 := aeval normalCoordinates
def linearMap : P25 →ₐ[ℚ] P10 := aeval linearClades
def coordinateMap : P10 →ₐ[ℚ] P25 := aeval affineCoordinates

/-- The explicit cubic inverse, in the order (u,r,b,e,f,d,g,h,i,j). -/
def zPolynomial : P10 := C (1 / 810 : ℚ) *
  ((X 0 + 16) * ((X 0)^2 - (X 1)^2 - 4 * X 3)
   + 3 * X 4 * ((X 0)^2 + 8 * X 0 + 12)
   - 3 * X 2 * (3 * X 2 + X 3 * X 0 + 4 * X 3 - 3 * X 4 + 2 * X 0 + 4)
   - 3 * X 5 * X 1 + 27 * (X 7 + X 8 - X 6))

def xPolynomial : P10 := C (1 / 2 : ℚ) * (X 0 + X 1 + 3 * zPolynomial)
def yPolynomial : P10 := C (1 / 2 : ℚ) * (X 0 - X 1 + 3 * zPolynomial)
def parameterSection : P3 →ₐ[ℚ] P10 := aeval ![xPolynomial, yPolynomial, zPolynomial]

/-- Replace g by zPolynomial. Its coefficient of g is the nonzero constant -1/30. -/
def chart : P10 →ₐ[ℚ] P10 :=
  aeval ![X 0, X 1, X 2, X 3, X 4, X 5, zPolynomial, X 7, X 8, X 9]
def inverseG : P10 := 30 * (zPolynomial + C (1 / 30 : ℚ) * X 6 - X 6)
def unchart : P10 →ₐ[ℚ] P10 :=
  aeval ![X 0, X 1, X 2, X 3, X 4, X 5, inverseG, X 7, X 8, X 9]

/-- Here coordinate 6 is z, rather than g. -/
def graphCoordinates : Fin 10 → P3 := ![
  X 0 + X 1 - 3 * X 2, X 0 - X 1,
  (X 0 + X 1 + 4) * X 2, X 0 * X 1 - 3 * X 2,
  (X 0 * X 1 + 5) * X 2, (X 0 - X 1) * X 2, X 2,
  X 0 * (X 2)^3, X 1 * (X 2)^3, X 0 * X 1 * (X 2)^6]
def graphParam : P10 →ₐ[ℚ] P3 := aeval graphCoordinates
def graphSection : P3 →ₐ[ℚ] P10 :=
  aeval ![C (1 / 2 : ℚ) * (X 0 + X 1 + 3 * X 6),
           C (1 / 2 : ℚ) * (X 0 - X 1 + 3 * X 6), X 6]

/-- Seven graph equations: five quadratic and two quartic. -/
def graphGenerators : Fin 7 → P10 := ![
  X 2 - (X 0 + 3 * X 6 + 4) * X 6,
  X 3 - (C (1 / 4 : ℚ) * ((X 0 + 3 * X 6)^2 - (X 1)^2) - 3 * X 6),
  X 4 - (X 3 + 3 * X 6 + 5) * X 6,
  X 5 - X 1 * X 6,
  X 7 - C (1 / 2 : ℚ) * (X 0 + X 1 + 3 * X 6) * (X 6)^3,
  X 8 - C (1 / 2 : ℚ) * (X 0 - X 1 + 3 * X 6) * (X 6)^3,
  X 9 - X 7 * X 8]
def graphIdeal : Ideal P10 := Ideal.span (Set.range graphGenerators)
def normalGenerators (i : Fin 7) : P10 := chart (graphGenerators i)
def normalIdeal : Ideal P10 := Ideal.span (Set.range normalGenerators)

def linearResiduals (i : Fin 25) : P25 := X i - coordinateMap (linearMap (X i))
def cladeIdeal : Ideal P25 :=
  Ideal.span (Set.range linearResiduals ∪ Set.range (fun i => coordinateMap (normalGenerators i)))
def AdmissibleInvariant (f : P25) : Prop :=
  ∀ t : Fin 3 → ℚ, (∀ i, t i ∈ Set.Ioo 0 1) → eval t (cladeParam f) = 0

end
end CladeIdeal.Pseudo
'''
(ROOT/'lean/CladeIdeal/PseudoDefs.lean').write_text(text)
# Complete rational table in the same observable coordinates, for the manuscript.
tex='''\\begin{table}[!ht]\\centering\\footnotesize
\\setlength{\\tabcolsep}{4pt}
\\begin{tabular}{lrrrrrrrrrrr}\\toprule
Clade & $1$ & $u$ & $r$ & $b$ & $e$ & $f$ & $d$ & $g$ & $h$ & $i$ & $j$\\\\\\midrule
'''
for cl,row in zip(clades,F.tolist()):
 assert all((c*1080).q==1 for c in row)
 tex+=cl+' & '+' & '.join(str(c*1080) for c in row)+'\\\\\n'
tex+='''\\bottomrule\\end{tabular}
\\caption{The complete pseudocaterpillar clade map: the table is $1080$ times
its coefficient matrix $M_{\\rm p}$ in the coordinate order $(1,u,r,b,e,f,d,g,h,i,j)$.
The observable coordinates are defined in Equation~\\eqref{eq:pseudo-coordinates}.}
\\label{tab:pseudo-map}
\\end{table}
'''
(ROOT/'docs/pseudo-coefficient-table.tex').write_text(tex)
print('Generated: exact probability/coordinate data, theorem-free Lean contract, full paper table')
print('Selected clades:',data['selected_rows'])
print('Ranks:',M.rank(),B.rank(),'inverse identity:',L*augF==s.Matrix([[0]+[int(i==j) for j in range(10)] for i in range(10)]))
