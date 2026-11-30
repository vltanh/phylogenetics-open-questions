import Mathlib

/-!
Canonical definitions for the finite split-moment presentation of the
Steel--Rodrigo RF exponential model.  This module has no proof imports.
-/
namespace MRPRF

noncomputable section

open scoped BigOperators

/-- Number of binary refinements of a vertex with `n+2` incident stubs. -/
def oddFact : ℕ → ℝ
  | 0 => 1
  | n + 1 => (2 * (n : ℝ) + 1) * oddFact n

/-- Positive compositions with `r+1` parts, total `m+r+1`, each part `b`
weighted by the actual binary-refinement count `(2*b-1)!!`. -/
def compCoeff : ℕ → ℕ → ℝ
  | 0, m => oddFact (m + 1)
  | r + 1, m => ∑ i ∈ Finset.range (m + 1),
      oddFact (i + 1) * compCoeff r (m - i)

/-- Exact common-split moment around a caterpillar with `m` internal vertices.
`q=exp(2*beta)` for the ordinary symmetric-difference RF convention. -/
def rfMoment (m : ℕ) (q : ℝ) : ℝ :=
  (∑ r ∈ Finset.range m,
    (q - 1) ^ r * compCoeff r (m - r - 1)) / oddFact m

abbrev Poly := MvPolynomial (Fin 2) ℝ

def x : Poly := MvPolynomial.X 0
def y : Poly := MvPolynomial.X 1

/-- `0` and `1` denote singleton Fitch sets; `2` denotes `{0,1}`. -/
abbrev State := Fin 3

def mergeState (s t : State) : State :=
  if s = t then s else if s = 2 then t else if t = 2 then s else 2

def mergeCost (s t : State) : ℕ :=
  if s ≠ t ∧ s ≠ 2 ∧ t ≠ 2 then 1 else 0

def leafState (b : Bool) : State := if b then 1 else 0

def leafWeight (b : Bool) : Poly := if b then y else x

inductive Tree where
  | leaf : ℕ → Tree
  | fork : Tree → Tree → Tree
  deriving DecidableEq, Repr

/-- Standard unordered binary-character Fitch recursion. -/
def fitch (χ : ℕ → Bool) : Tree → State × ℕ
  | .leaf a => (leafState (χ a), 0)
  | .fork a b =>
      let u := fitch χ a
      let v := fitch χ b
      (mergeState u.1 v.1, u.2 + v.2 + mergeCost u.1 v.1)

/-- A caterpillar on the consecutive leaves `start,...,start+k` (size `k+1`). -/
def caterpillar (start : ℕ) : ℕ → Tree
  | 0 => .leaf start
  | k + 1 => .fork (caterpillar start k) (.leaf (start + k + 1))

/-- Side size `h+1`; the total leaf count is `2*h+4`.
The central NNI has four pendant subtrees `A,a,b,D`. -/
def trueTree (h : ℕ) : Tree :=
  .fork (.fork (caterpillar 0 h) (.leaf (2 * h + 2)))
    (.fork (.leaf (2 * h + 3)) (caterpillar (h + 1) h))

def alternativeTree (h : ℕ) : Tree :=
  .fork (.fork (caterpillar 0 h) (caterpillar (h + 1) h))
    (.fork (.leaf (2 * h + 2)) (.leaf (2 * h + 3)))

/-- The character-score change across the central NNI, with the costs inside
A and D cancelled. -/
def localDifference (s t : State) (a b : Bool) : ℤ :=
  ((mergeCost s (leafState a) + mergeCost (leafState b) t +
    mergeCost (mergeState s (leafState a)) (mergeState (leafState b) t) : ℕ) : ℤ) -
  ((mergeCost s t + mergeCost (leafState a) (leafState b) +
    mergeCost (mergeState s t) (mergeState (leafState a) (leafState b)) : ℕ) : ℤ)

/-- Fitch root-state generating polynomials, in the actual leaf-count variables
X (state zero) and Y (state one). -/
structure Mass where
  zero : Poly
  one : Poly
  both : Poly

def massAt (a : Mass) (s : State) : Poly :=
  if s = 0 then a.zero else if s = 1 then a.one else a.both

def leafMass : Mass := ⟨x, y, 0⟩

def joinMass (a b : Mass) : Mass :=
  ⟨a.zero * b.zero + a.zero * b.both + a.both * b.zero,
   a.one * b.one + a.one * b.both + a.both * b.one,
   a.zero * b.one + a.one * b.zero + a.both * b.both⟩

def treeMass : Tree → Mass
  | .leaf _ => leafMass
  | .fork a b => joinMass (treeMass a) (treeMass b)

/-- Root-state polynomial of an h-leaf caterpillar; index zero is unused. -/
def caterMass : ℕ → Mass
  | 0 => ⟨0, 0, 1⟩
  | h + 1 => joinMass (caterMass h) leafMass

def massTotal (a : Mass) : Poly := a.zero + a.one + a.both

def imbalance (a : Mass) : Poly := y * a.zero - x * a.one

/-- Direct finite weighted-character sum for the NNI, using actual Fitch costs. -/
def nniCharacter (a d : Mass) : Poly :=
  ∑ s : State, ∑ t : State, ∑ b : Bool, ∑ c : Bool,
    MvPolynomial.C (localDifference s t b c : ℝ) *
      massAt a s * massAt d t * leafWeight b * leafWeight c

/-- The factor remaining after XY is removed from the even-caterpillar
Fitch imbalance.  Its recurrence follows from two actual Fitch joins. -/
def evenCore : ℕ → Poly
  | 0 => 0
  | r + 1 => (x - y) * (x + y) ^ (2 * r) + x * y * evenCore r

/-- The coefficient moment for a monomial X^a Y^b after removing X²Y².
This is a finite double-factorial expression, not an integral. -/
def momentWeight (a b : ℕ) : ℝ :=
  oddFact (a + 1) * oddFact (b + 1) /
    (2 ^ (a + b + 2) * (a + b + 2).factorial)

/-- The unshifted split-size moment.  Terms supported on constant characters
are set to zero; none occur in the NNI difference polynomial. -/
def rawWeight (a b : ℕ) : ℝ :=
  if 1 ≤ a ∧ 1 ≤ b then
    oddFact (a - 1) * oddFact (b - 1) /
      (2 ^ (a + b - 2) * (a + b - 2).factorial)
  else 0

noncomputable def weightEval (w : (Fin 2 →₀ ℕ) → ℝ) : Poly →ₗ[ℝ] ℝ :=
  (Finsupp.lsum ℝ (fun e => w e • (LinearMap.id : ℝ →ₗ[ℝ] ℝ))).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

noncomputable def moment : Poly →ₗ[ℝ] ℝ :=
  weightEval (fun e => momentWeight (e 0) (e 1))

noncomputable def rawMoment : Poly →ₗ[ℝ] ℝ :=
  weightEval (fun e => rawWeight (e 0) (e 1))

noncomputable def crossMoment (r k : ℕ) : ℝ :=
  moment ((x * y) ^ k * (x - y) * evenCore r)

noncomputable def pairMoment (r s k : ℕ) : ℝ :=
  moment ((x * y) ^ k * evenCore r * evenCore s)

/-- Uniform split-count normalization, equal to 4^m / binom(2m,m). -/
def centralRatio (m : ℕ) : ℝ :=
  2 ^ m * (m.factorial : ℝ) / oddFact m

/-- Side size `2*r+2`, total `4*r+6` leaves.  This definition is the actual
finite Fitch-character moment; its positive closed form is proved separately. -/
noncomputable def uniformGap (r : ℕ) : ℝ :=
  centralRatio (4 * r + 4) / 2 *
    rawMoment (nniCharacter (caterMass (2 * r + 2)) (caterMass (2 * r + 2)))

/-- Positive moment of `(XY)^k (X-Y)^2`. -/
def positiveMoment (k : ℕ) : ℝ :=
  (2 * (k : ℝ) + 3) * oddFact (k + 1) ^ 2 /
    (2 ^ (2 * k + 2) * ((2 * k + 4).factorial : ℝ))

/-- Actual per-character score difference on the explicit labeled NNI trees. -/
def scoreDelta (h : ℕ) (χ : ℕ → Bool) : ℝ :=
  ((fitch χ (trueTree h)).2 : ℝ) - ((fitch χ (alternativeTree h)).2 : ℝ)

/-- A source binary tree has exactly n-3 internal split characters. -/
def sourceGap (r : ℕ) (χ : Fin (4 * r + 3) → ℕ → Bool) : ℝ :=
  ∑ j, scoreDelta (2 * r + 1) (χ j)

/-- A sufficient finite-size risk certificate for the ordinary RF model. -/
noncomputable def certificateMargin (r : ℕ) (q : ℝ) : ℝ :=
  uniformGap r - (4 * (r : ℝ) + 3) * (rfMoment (4 * r + 4) q - 1)

end

end MRPRF
