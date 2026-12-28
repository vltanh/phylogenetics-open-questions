import Mathlib

/-! The fifteen coordinates are in Allman, Degnan and Rhodes (2011), Table 5
order, with Lean indices 0,...,14 standing for the paper's u₁,...,u₁₅.
All forward probabilities below are the published Appendix B formulas.
For the caterpillar and pseudocaterpillar, w = exp(-6 z). -/

noncomputable section
namespace QuintetImages

abbrev Law := Fin 15 → ℝ
def ClosedUnit (a : ℝ) : Prop := 0 ≤ a ∧ a ≤ 1
def PosUnit (a : ℝ) : Prop := 0 < a ∧ a ≤ 1
def OpenUnit (a : ℝ) : Prop := 0 < a ∧ a < 1

@[ext] structure BData where
  x : ℝ
  r : ℝ
  m : ℝ
  n : ℝ

@[ext] structure CData where
  x : ℝ
  y : ℝ
  m : ℝ
  n : ℝ
  p : ℝ

@[ext] structure PData where
  x : ℝ
  y : ℝ
  m : ℝ
  p : ℝ

def bEncode (d : BData) : Law :=
  let a := 1 - 2*d.x/3 - 2*d.r/3 + d.m/3 + d.n/15
  let b := d.r/3 - d.m/6 - d.n/10
  let c := d.x/3 - d.m/3 + d.n/15
  let e := d.m/6 - d.n/10
  let f := d.n/15
  ![a,b,b,c,e,e,f,f,e,f,f,e,c,f,f]

def cEncode (d : CData) : Law :=
  let a := 1 - 2*d.x/3 - 2*d.y/3 + d.m/3 + d.n/18 + d.p/90
  let b := d.y/3 - d.m/6 - d.n/9 + d.p/90
  let c := d.y/3 - d.m/6 - d.n/18 - 2*d.p/45
  let e := d.x/3 - d.m/3 + d.n/18 + d.p/90
  let f := d.m/6 - d.n/9 + d.p/90
  let g := d.m/6 - d.n/18 - 2*d.p/45
  let h := d.n/18 + d.p/90
  ![a,b,c,e,f,g,h,h,g,h,h,f,e,h,h]

def pEncode (d : PData) : Law :=
  let a := 1 - 2*d.x/3 - 2*d.y/3 + 4*d.m/9 - 2*d.p/45
  let b := d.y/3 - 5*d.m/18 + d.p/90
  let c := d.x/3 - 5*d.m/18 + d.p/90
  let e := d.m/18 + d.p/90
  let f := d.m/9 - 2*d.p/45
  ![a,b,b,c,e,e,e,f,e,e,f,e,c,e,e]

def bDecode (u : Law) : BData :=
  ⟨3*u 3 + 6*u 4 + 6*u 6, 3*u 1 + 3*u 4 + 9*u 6,
   6*u 4 + 9*u 6, 15*u 6⟩

def cDecode (u : Law) : CData :=
  ⟨3*u 3 + 3*u 4 + 3*u 5 + 6*u 6, 3*u 1 + 3*u 5 + 9*u 6,
   3*u 4 + 3*u 5 + 9*u 6, 3*u 5 - 3*u 4 + 15*u 6,
   15*u 4 - 15*u 5 + 15*u 6⟩

def pDecode (u : Law) : PData :=
  ⟨3*u 3 + 9*u 4 + 3*u 7, 3*u 1 + 9*u 4 + 3*u 7,
   12*u 4 + 3*u 7, 30*u 4 - 15*u 7⟩

def bParam (x y z : ℝ) : BData := ⟨x, y*z, x*y*z, x*y^3*z⟩
def cParam (x y w : ℝ) : CData := ⟨x, y, x*y, x*y^3, x*y^3*w⟩
def pParam (x y w : ℝ) : PData := ⟨x, y, x*y, x*y*w⟩
def balanced (x y z : ℝ) : Law := bEncode (bParam x y z)
def caterpillar (x y w : ℝ) : Law := cEncode (cParam x y w)
def pseudocaterpillar (x y w : ℝ) : Law := pEncode (pParam x y w)

/-- Explicit affine consistency, a conjunction of fifteen linear equalities. -/
def BHull (u : Law) : Prop := u = bEncode (bDecode u)
def CHull (u : Law) : Prop := u = cEncode (cDecode u)
def PHull (u : Law) : Prop := u = pEncode (pDecode u)

def BClosed (d : BData) : Prop :=
  ClosedUnit d.x ∧ ClosedUnit d.r ∧ d.m = d.x*d.r ∧ d.x*d.r^3 ≤ d.n ∧ d.n ≤ d.x*d.r
def BFinite (d : BData) : Prop :=
  PosUnit d.x ∧ PosUnit d.r ∧ d.m = d.x*d.r ∧ d.x*d.r^3 ≤ d.n ∧ d.n ≤ d.x*d.r
def BOpen (d : BData) : Prop :=
  OpenUnit d.x ∧ OpenUnit d.r ∧ d.m = d.x*d.r ∧ d.x*d.r^3 < d.n ∧ d.n < d.x*d.r

def CClosed (d : CData) : Prop :=
  ClosedUnit d.x ∧ ClosedUnit d.y ∧ d.m = d.x*d.y ∧ d.n = d.m*d.y^2 ∧ 0 ≤ d.p ∧ d.p ≤ d.n
def CFinite (d : CData) : Prop :=
  PosUnit d.x ∧ PosUnit d.y ∧ d.m = d.x*d.y ∧ d.n = d.m*d.y^2 ∧ 0 < d.p ∧ d.p ≤ d.n
def COpen (d : CData) : Prop :=
  OpenUnit d.x ∧ OpenUnit d.y ∧ d.m = d.x*d.y ∧ d.n = d.m*d.y^2 ∧ 0 < d.p ∧ d.p < d.n

def PClosed (d : PData) : Prop :=
  ClosedUnit d.x ∧ ClosedUnit d.y ∧ d.m = d.x*d.y ∧ 0 ≤ d.p ∧ d.p ≤ d.m
def PFinite (d : PData) : Prop :=
  PosUnit d.x ∧ PosUnit d.y ∧ d.m = d.x*d.y ∧ 0 < d.p ∧ d.p ≤ d.m
def POpen (d : PData) : Prop :=
  OpenUnit d.x ∧ OpenUnit d.y ∧ d.m = d.x*d.y ∧ 0 < d.p ∧ d.p < d.m

def BModel (domain : ℝ → Prop) (u : Law) : Prop :=
  ∃ x y z : ℝ, domain x ∧ domain y ∧ domain z ∧ u = balanced x y z
def CModel (domain : ℝ → Prop) (u : Law) : Prop :=
  ∃ x y w : ℝ, domain x ∧ domain y ∧ domain w ∧ u = caterpillar x y w
def PModel (domain : ℝ → Prop) (u : Law) : Prop :=
  ∃ x y w : ℝ, domain x ∧ domain y ∧ domain w ∧ u = pseudocaterpillar x y w

def bRoot (d : BData) : ℝ := Real.sqrt (d.n / (d.x*d.r))
def bInverse (d : BData) : ℝ × ℝ × ℝ := (d.x, bRoot d, d.r / bRoot d)
def cInverse (d : CData) : ℝ × ℝ × ℝ := (d.x, d.y, d.p / d.n)
def pInverse (d : PData) : ℝ × ℝ × ℝ := (d.x, d.y, d.p / d.m)

def StrictLaw (u : Law) : Prop := (∀ i, 0 < u i) ∧ (∑ i, u i) = 1
def BalancedOrders (u : Law) : Prop :=
  u 1 < u 0 ∧ u 3 < u 0 ∧ u 4 < u 1 ∧ u 4 < u 3 ∧ u 6 < u 4
def linearWitness : Law := bEncode ⟨1/2,1/2,1/5,1/20⟩
def algebraicWitness : Law := bEncode ⟨1/2,1/2,1/4,1/100⟩

def node {E : Type} [Fintype E] (p a : E → ℕ) : ℝ := ((∏ e, p e ^ a e : ℕ) : ℝ)⁻¹
def sample {E : Type} (p : E → ℕ) (i : ℕ) (e : E) : ℝ := ((p e : ℝ)⁻¹) ^ (i+1)
def powerTerm {E : Type} [Fintype E] (a : E → ℕ) (x : E → ℝ) : ℝ := ∏ e, x e ^ a e

def powerSums {E H : Type} [Fintype E] [DecidableEq E] [Fintype H] (d : ℕ)
    (a : H → E → ℕ) : Finset (E → ℕ) := by
  classical
  exact Finset.univ.image fun f : Fin d → H => ∑ i, a (f i)

def pullback {E J H : Type} [Fintype E] [Fintype J] [Fintype H] {d : ℕ}
    (a : H → E → ℕ) (b : J → Fin d → H → ℝ) (c : J → ℝ) (x : E → ℝ) : ℝ :=
  ∑ j, c j * ∏ i, ∑ h, b j i h * powerTerm (a h) x

def contrast (u v w : Law) : ℝ := (cDecode w).x - (cDecode u).x * (cDecode v).x

def average (u v : Law) : Law := fun i => (u i + v i)/2

end QuintetImages
