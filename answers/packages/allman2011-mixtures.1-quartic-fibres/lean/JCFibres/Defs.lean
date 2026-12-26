import Mathlib

/-! Canonical definitions only. No research-result proofs are imported here.
The Fourier formula is the JC specialization of Allman et al. (2011), Eq. (2).
The split is 12|34; parameters are Fourier edge factors, not branch lengths. -/

noncomputable section
namespace JCFibres

@[ext] structure Params where
  p : ℝ
  a1 : ℝ
  a2 : ℝ
  a3 : ℝ
  a4 : ℝ
  e : ℝ
  b1 : ℝ
  b2 : ℝ
  b3 : ℝ
  b4 : ℝ
  f : ℝ

@[ext] structure Obs where
  m : Fin 3 → Fin 3 → ℝ
  x : ℝ
  y : ℝ
  z : ℝ

noncomputable instance : DecidableEq Params := Classical.decEq _
noncomputable instance : DecidableEq Obs := Classical.decEq _

def cherry (x y : ℝ) : Fin 3 → ℝ := ![x, y, x * y]

def observe (v : Params) : Obs where
  m i j := v.p * v.e * cherry v.a1 v.a2 i * cherry v.a3 v.a4 j +
    (1 - v.p) * v.f * cherry v.b1 v.b2 i * cherry v.b3 v.b4 j
  x := v.p * v.a1 * v.a2 + (1 - v.p) * v.b1 * v.b2
  y := v.p * v.a3 * v.a4 + (1 - v.p) * v.b3 * v.b4
  z := v.p * v.a1 * v.a2 * v.a3 * v.a4 +
    (1 - v.p) * v.b1 * v.b2 * v.b3 * v.b4

def swap (v : Params) : Params :=
  ⟨1-v.p, v.b1, v.b2, v.b3, v.b4, v.f, v.a1, v.a2, v.a3, v.a4, v.e⟩

def edgeList (v : Params) : List ℝ :=
  [v.a1,v.a2,v.a3,v.a4,v.e,v.b1,v.b2,v.b3,v.b4,v.f]

def Biological (v : Params) : Prop :=
  0 < v.p ∧ v.p < 1 ∧ ∀ a ∈ edgeList v, 0 < a ∧ a ≤ 1

def Interior (v : Params) : Prop :=
  0 < v.p ∧ v.p < 1 ∧ ∀ a ∈ edgeList v, 0 < a ∧ a < 1

def Nonzero (v : Params) : Prop :=
  v.p ≠ 0 ∧ 1-v.p ≠ 0 ∧ ∀ a ∈ edgeList v, a ≠ 0

def delta (d : Obs) : ℝ := d.m 0 0 * d.m 1 1 - d.m 0 1 * d.m 1 0
def covariance (d : Obs) : ℝ := d.z - d.x * d.y

def ell1 (d : Obs) : ℝ :=
  (d.m 1 0 * d.m 2 1 - d.m 2 0 * d.m 1 1) / delta d
def ell2 (d : Obs) : ℝ :=
  (d.m 2 0 * d.m 0 1 - d.m 0 0 * d.m 2 1) / delta d

def leftA (d : Obs) (t : ℝ) : ℝ := -ell1 d * t - ell2 d
def leftL (d : Obs) (t : ℝ) : ℝ := leftA d t ^ 2 / t
def dual (d : Obs) (t : ℝ) (j : Fin 3) : ℝ := d.m 0 j - t * d.m 1 j
def rightR (d : Obs) (t : ℝ) : ℝ := dual d t 2 ^ 2 / (dual d t 0 * dual d t 1)

def affinePoly (a b : ℝ) : Polynomial ℝ := Polynomial.C a * Polynomial.X + Polynomial.C b
def leftPoly (d : Obs) : Polynomial ℝ := affinePoly (-ell1 d) (-ell2 d)
def dualPoly (d : Obs) (j : Fin 3) : Polynomial ℝ := affinePoly (-d.m 1 j) (d.m 0 j)

def quartic (d : Obs) : Polynomial ℝ :=
  (Polynomial.C d.x * Polynomial.X - leftPoly d ^ 2) * dualPoly d 2 ^ 2 +
  (Polynomial.C d.y * leftPoly d ^ 2 - Polynomial.C d.z * Polynomial.X) *
    dualPoly d 0 * dualPoly d 1

def Regular (d : Obs) : Prop := delta d ≠ 0 ∧ covariance d ≠ 0 ∧ quartic d ≠ 0

def ratioA (v : Params) : ℝ := v.a1 / v.a2
def ratioB (v : Params) : ℝ := v.b1 / v.b2
def encode (v : Params) : ℝ × ℝ := (ratioA v, ratioB v)

def weight (d : Obs) (t u : ℝ) : ℝ :=
  (d.x - leftL d u) / (leftL d t - leftL d u)

def decode (d : Obs) (t u : ℝ) : Params where
  p := weight d t u
  a1 := leftA d t
  a2 := leftA d t / t
  a3 := dual d u 2 / dual d u 1
  a4 := dual d u 2 / dual d u 0
  e := (dual d u 0 * dual d u 1) /
    (dual d u 2 * (t-u) * (leftA d t / t) * weight d t u)
  b1 := leftA d u
  b2 := leftA d u / u
  b3 := dual d t 2 / dual d t 1
  b4 := dual d t 2 / dual d t 0
  f := (dual d t 0 * dual d t 1) /
    (dual d t 2 * (u-t) * (leftA d u / u) * (1-weight d t u))

def Candidate (d : Obs) (t u : ℝ) : Prop :=
  (quartic d).eval t = 0 ∧ (quartic d).eval u = 0 ∧
  t ≠ u ∧ t ≠ 0 ∧ u ≠ 0 ∧ leftA d t ≠ 0 ∧ leftA d u ≠ 0 ∧
  leftL d t ≠ leftL d u ∧
  (∀ j, dual d t j ≠ 0) ∧ (∀ j, dual d u j ≠ 0) ∧
  weight d t u ≠ 0 ∧ 1-weight d t u ≠ 0

def planeCompatible (d : Obs) : Prop :=
  ∀ j, ell1 d * d.m 0 j + ell2 d * d.m 1 j + d.m 2 j = 0

noncomputable def roots (d : Obs) : Finset ℝ := by
  classical
  exact (quartic d).roots.toFinset
noncomputable def candidates (d : Obs) : Finset (ℝ × ℝ) := by
  classical
  exact ((roots d).product (roots d)).filter fun r => Candidate d r.1 r.2
noncomputable def biologicalPairs (d : Obs) : Finset (ℝ × ℝ) := by
  classical
  exact (candidates d).filter fun r => Biological (decode d r.1 r.2)
noncomputable def fibreList (d : Obs) : Finset Params :=
  (biologicalPairs d).image fun r => decode d r.1 r.2

def edgeFactor (a : ℝ) (g : ℕ) : ℝ := if g = 0 then 1 else a
def xor4 (g1 g2 g3 g4 : Fin 4) : ℕ :=
  Nat.xor (Nat.xor g1.val g2.val) (Nat.xor g3.val g4.val)

def fourierTree (a b c d e : ℝ) (g1 g2 g3 g4 : Fin 4) : ℝ :=
  if xor4 g1 g2 g3 g4 = 0 then
    edgeFactor a g1.val * edgeFactor b g2.val *
    edgeFactor c g3.val * edgeFactor d g4.val *
    edgeFactor e (Nat.xor g1.val g2.val)
  else 0

def fourierMix (v : Params) (g1 g2 g3 g4 : Fin 4) : ℝ :=
  v.p * fourierTree v.a1 v.a2 v.a3 v.a4 v.e g1 g2 g3 g4 +
  (1-v.p) * fourierTree v.b1 v.b2 v.b3 v.b4 v.f g1 g2 g3 g4

def cherryIndex (g h : Fin 4) : Fin 3 := if g = 0 then 1 else if h = 0 then 0 else 2

def fourierFromObs (d : Obs) (g1 g2 g3 g4 : Fin 4) : ℝ :=
  if xor4 g1 g2 g3 g4 ≠ 0 then 0 else
  if Nat.xor g1.val g2.val ≠ 0 then d.m (cherryIndex g1 g2) (cherryIndex g3 g4)
  else if g1 = 0 then (if g3 = 0 then 1 else d.y)
  else if g3 = 0 then d.x else d.z

end JCFibres
