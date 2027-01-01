module

public import Mathlib

@[expose] public noncomputable section

namespace ReversibleGamma

noncomputable def width (a d t : ℝ) := d + (1+t) ^ (-a)
noncomputable def warp (a b d t : ℝ) := (width a d t) ^ (-b)
noncomputable def speed (a b d t : ℝ) :=
  a*b * (width a d t)^(-b-1) * (1+t)^(-a-1)
noncomputable def score (a b d t : ℝ) :=
  (a+1)*d + (1-a*b)*(1+t)^(-a)
noncomputable def bend (a b d t : ℝ) :=
  (speed a b d t / ((1+t)*width a d t)) * score a b d t

/-- Length units absorb the scale of the gamma law. -/
noncomputable def survival (p α t : ℝ) := p + (1-p)*(1+t)^(-α)

structure Rates where
  p : ℝ
  shape : ℝ
  mass_nonneg : 0 ≤ p
  mass_lt_one : p < 1
  shape_pos : 0 < shape

/-- Local order places one positive pendant second on each side. All leaf distances are positive. -/
structure Geometry where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  a_nn : 0 ≤ a
  b_pos : 0 < b
  c_nn : 0 ≤ c
  d_pos : 0 < d
  e_nonneg : 0 ≤ e
  across_pos : 0 < e+a+c

inductive Reading | empty | left | right | both | cross | leftTriple | rightTriple | allFour
  deriving DecidableEq, Fintype

open Reading

def span (g : Geometry) : Reading → ℝ
  | empty => 0
  | left => g.a+g.b
  | right => g.c+g.d
  | both => (g.a+g.b)+(g.c+g.d)
  | cross => g.e+g.a+g.c
  | leftTriple => g.e+(g.a+g.b)+g.c
  | rightTriple => g.e+g.a+(g.c+g.d)
  | allFour => g.e+(g.a+g.b)+(g.c+g.d)

noncomputable def readings (r : Rates) (g : Geometry) (i : Reading) := survival r.p r.shape (span g i)

/-- Three Laplace readings at the two sides of a rectangle and their sum. -/
noncomputable def spectralTriple (r : Rates) (x y : ℝ) : ℝ × ℝ × ℝ :=
  (survival r.p r.shape x, survival r.p r.shape y, survival r.p r.shape (x+y))

/-- On an equilateral tripod, these two moments determine all partition weights. -/
noncomputable def tripodMoments (p α x : ℝ) := (survival p α (2*x), survival p α (3*x))

end ReversibleGamma

namespace ReversibleGamma

open Finset
abbrev Part := Fin 15
abbrev Leaf := Fin 4

/-- Each leaf maps to the first leaf in its block. -/
def rep : Part → Leaf → Leaf :=
  ![![0, 1, 2, 3],
    ![0, 0, 2, 3],
    ![0, 1, 0, 3],
    ![0, 1, 1, 3],
    ![0, 1, 2, 0],
    ![0, 1, 2, 1],
    ![0, 1, 2, 2],
    ![0, 0, 0, 3],
    ![0, 0, 2, 0],
    ![0, 0, 2, 2],
    ![0, 1, 0, 0],
    ![0, 1, 0, 1],
    ![0, 1, 1, 0],
    ![0, 1, 1, 1],
    ![0, 0, 0, 0]]

/-- The exact cluster-partition weights from the connectivity moments,
by Möbius inversion on the four-element partition lattice. -/
def exactWeights (m : Part → ℝ) : Part → ℝ :=
  ![m 0 - m 1 - m 2 - m 3 - m 4 - m 5 - m 6 + 2 * m 7 + 2 * m 8 + m 9 + 2 * m 10 + m 11 + m 12 + 2 * m 13 - 6 * m 14,
    m 1 - m 7 - m 8 - m 9 + 2 * m 14,
    m 2 - m 7 - m 10 - m 11 + 2 * m 14,
    m 3 - m 7 - m 12 - m 13 + 2 * m 14,
    m 4 - m 8 - m 10 - m 12 + 2 * m 14,
    m 5 - m 8 - m 11 - m 13 + 2 * m 14,
    m 6 - m 9 - m 10 - m 13 + 2 * m 14,
    m 7 - m 14,
    m 8 - m 14,
    m 9 - m 14,
    m 10 - m 14,
    m 11 - m 14,
    m 12 - m 14,
    m 13 - m 14,
    m 14]

/-- Summation over all coarsenings. -/
def cumulative (m : Part → ℝ) : Part → ℝ :=
  ![m 0 + m 1 + m 2 + m 3 + m 4 + m 5 + m 6 + m 7 + m 8 + m 9 + m 10 + m 11 + m 12 + m 13 + m 14,
    m 1 + m 7 + m 8 + m 9 + m 14,
    m 2 + m 7 + m 10 + m 11 + m 14,
    m 3 + m 7 + m 12 + m 13 + m 14,
    m 4 + m 8 + m 10 + m 12 + m 14,
    m 5 + m 8 + m 11 + m 13 + m 14,
    m 6 + m 9 + m 10 + m 13 + m 14,
    m 7 + m 14,
    m 8 + m 14,
    m 9 + m 14,
    m 10 + m 14,
    m 11 + m 14,
    m 12 + m 14,
    m 13 + m 14,
    m 14]

inductive Split | ab | ac | ad deriving DecidableEq, Fintype

/-- Reindex the partition into the canonical local split order. -/
def localPart : Split → Part → Part
  | .ab => ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  | .ac => ![0, 2, 1, 3, 4, 6, 5, 7, 10, 11, 8, 9, 12, 13, 14]
  | .ad => ![0, 4, 2, 6, 1, 5, 3, 10, 8, 12, 7, 11, 9, 13, 14]

/-- Length of the union of the minimal subtrees joining the blocks. -/
def forestLength (g : Geometry) : Part → ℝ :=
  ![0,
    g.a+g.b,
    g.a+g.c+g.e,
    g.b+g.c+g.e,
    g.a+g.d+g.e,
    g.b+g.d+g.e,
    g.c+g.d,
    g.a+g.b+g.c+g.e,
    g.a+g.b+g.d+g.e,
    g.a+g.b+g.c+g.d,
    g.a+g.c+g.d+g.e,
    g.a+g.b+g.c+g.d+g.e,
    g.a+g.b+g.c+g.d+g.e,
    g.b+g.c+g.d+g.e,
    g.a+g.b+g.c+g.d+g.e]

/-- The split's two-cherry partition, in global coordinates. -/
def displayedPart (s : Split) : Part := localPart s 9

noncomputable def moments (r : Rates) (g : Geometry) (s : Split) (i : Part) :=
  survival r.p r.shape (forestLength g (localPart s i))

/-- A star uses the first split as its unique encoding. -/
def Canonical (g : Geometry) (s : Split) := g.e = 0 → s = .ab

section Colors
variable {S : Type*} [DecidableEq S]

def copied (x y : S) : ℝ := if x = y then 1 else 0

/-- One independent draw per cluster. Leaves in the same cluster must agree. -/
def colorKernel (π : S → ℝ) (j : Part) (x : Leaf → S) :=
  ∏ l : Leaf, if rep j l = l then π (x l) else copied (x l) (x (rep j l))

noncomputable def colorMix (π : S → ℝ) (w : Part → ℝ) (x : Leaf → S) :=
  ∑ j, w j * colorKernel π j x

/-- The marginalized site-pattern map, with shared frequencies for the
variable and invariant classes. -/
noncomputable def siteLaw (π : S → ℝ) (r : Rates) (g : Geometry) (s : Split) :=
  colorMix π (exactWeights (moments r g s))

end Colors

/-- Deleting edge i separates these leaves from their complement. -/
def shore : Fin 5 → Leaf → Bool := ![fun l => l == 0, fun l => l == 1,
  fun l => l == 2, fun l => l == 3, fun l => decide (l < 2)]

/-- A block requires an edge exactly when it contains leaves on both shores. -/
def required (j : Part) (i : Fin 5) : Bool :=
  decide (∃ l : Leaf, shore i l ≠ shore i (rep j l))

/-- A true partition k connects every block demanded by partition j. -/
def refines (j k : Part) : Bool := decide (∀ l, rep k l = rep k (rep j l))

section
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The added mass on constant patterns is p times the difference of the
invariant-class and variable-class frequencies. -/
noncomputable def separateLaw (π η : S → ℝ) (r : Rates) (g : Geometry) (s : Split) (x : Leaf → S) :=
  siteLaw π r g s x + if ∀ l, x l = x 0 then r.p * (η (x 0) - π (x 0)) else 0

/-- The off-diagonal joint probability of any fixed distinct pair of states at
leaves at scaled distance d. An invariant site contributes zero. -/
noncomputable def pairOff (π : S → ℝ) (r : Rates) (x y : S) (d : ℝ) :=
  (1-survival r.p r.shape d) * (π x * π y)

end

end ReversibleGamma

namespace ReversibleGamma

/-- Laplace readings at a pair of proportional arguments. -/
def ratePair (r : Rates) (B x : ℝ) :=
  (survival r.p r.shape x, survival r.p r.shape (B*x))

/-- Inner product in the stationary distribution. -/
def weight {Ω : Type*} [Fintype Ω] (π f g : Ω → ℝ) : ℝ :=
  ∑ x, π x * f x * g x

/-- Projection away from the constant function. -/
def centered {Ω : Type*} [Fintype Ω] (π f g : Ω → ℝ) : Ω → ℝ :=
  fun x => f x * g x - weight π f g

/-- The repeated-space part of a squared mode in the diagonalizing basis. -/
def rest {Ω : Type*} (w f : Ω → ℝ) (b : ℝ) : Ω → ℝ :=
  fun x => f x ^ 2 - 1 - b * w x

/-- Bounds from a tied cherry at the short distance of a resolved two-distance quartet.
Lengths include the reciprocal shape. The two nonconstant rates are m and n. -/
structure Fork where
  a : ℝ
  b : ℝ
  e : ℝ
  r : ℝ
  m : ℝ
  n : ℝ
  ar : 0 ≤ a
  br : r ≤ b
  order : a ≤ b
  bridge : 0 < e
  pos : 0 < r
  upper : b ≤ e+r
  mpos : 0 < m
  npos : 0 < n
  distinct : m ≠ n

def Fork.long (t : Fork) := t.b+t.e+t.r
def Fork.h (t : Fork) := t.m*t.r
def Fork.H (t : Fork) := t.n*t.r
def Fork.Z (t : Fork) := t.m*t.long
def Fork.W (t : Fork) := t.n*t.long
def Fork.P (t : Fork) := t.m*(t.a+t.b)+t.n*(t.e+t.r)
def Fork.Q (t : Fork) := t.n*(t.a+t.b)+t.m*(t.e+t.r)
def Fork.T (t : Fork) := t.m*(t.a+t.e+t.r)+t.n*t.b

/-- Readings obtained by cancelling the common nonzero products of mode coefficients.
ρ and κ are the coefficients of w and z in the square of z. -/
def forkData (ρ κ : ℝ) (r : Rates) (t : Fork) :=
  let L := survival r.p r.shape
  (L (2*t.h), L (2*t.H), L t.Z, L t.W, L (t.Z+t.H),
    κ * L (t.W+t.H), ρ * L (t.W+t.h), L t.P, ρ * L (t.P+t.h),
    if κ = 0 then (L t.Q, L (t.Q+t.H)) else (0,0),
    if ρ = 0 then (L t.T, L (t.T+t.H)) else (0,0))

/-- Probabilities on a symmetric binary quartet with within-cherry argument x
and between-cherry argument 2x, in the sign basis. -/
def signs (r : Rates) (x : ℝ) (i j k l : ℝ) :=
  (1 + (i*j+k*l)*survival r.p r.shape x +
    ((i+j)*(k+l)+i*j*k*l)*survival r.p r.shape (2*x))/16

/-- A tripod probability expanded by the partition of the three leaves. -/
def tripodCell {Ω : Type*} [DecidableEq Ω] (π : Ω → ℝ) (r : Rates) (x : ℝ) (i j k : Ω) :=
  let a := survival r.p r.shape (2*x)
  let b := survival r.p r.shape (3*x)
  b * (if i = j ∧ j = k then π i else 0) +
    (a-b) * ((if i = j then π i * π k else 0) + (if i = k then π i * π j else 0)
      + (if j = k then π i * π j else 0)) +
    (1-3*a+2*b)*π i*π j*π k

end ReversibleGamma

namespace ReversibleGamma

/-- A complete real orthonormal basis for the stationary inner product.
The application uses an eigenbasis containing the constant mode. -/
structure Modes {Ω I : Type*} [Fintype Ω] [Fintype I]
    (π : Ω → ℝ) (U : I → Ω → ℝ) : Prop where
  unit : ∀ i, weight π (U i) (U i) = 1
  perp : ∀ i j, i ≠ j → weight π (U i) (U j) = 0
  expand : ∀ (f : Ω → ℝ) (x : Ω), ∑ i, weight π (U i) f * U i x = f x

/-- Spectral action on functions at the states. With decay eigenvalues this is
the negative generator, and with their exponentials it is the transition operator. -/
def action {Ω I : Type*} [Fintype Ω] [Fintype I]
    (π : Ω → ℝ) (U : I → Ω → ℝ) (v : I → ℝ) (f : Ω → ℝ) (x : Ω) :=
  ∑ i, v i * weight π (U i) f * U i x

def meanDiagonal {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (π : Ω → ℝ) (G : (Ω → ℝ) → Ω → ℝ) :=
  ∑ x, π x * G (fun y => if y = x then 1 else 0) x

def pairTransition {Ω I : Type*} [Fintype Ω] [Fintype I]
    (π : Ω → ℝ) (U : I → Ω → ℝ) (v : I → ℝ) (r : Rates) (d : ℝ) :=
  action π U (fun i => survival r.p r.shape (d * v i))

/-- Condition at one end of the internal edge and propagate functions from the leaves. -/
def prune {Ω I : Type*} [Fintype Ω] [Fintype I]
    (π : Ω → ℝ) (U : I → Ω → ℝ) (v : I → ℝ) (g : Geometry)
    (f₁ f₂ f₃ f₄ : Ω → ℝ) (z : ℝ) :=
  let P := fun t => action π U (fun i => Real.exp (-(t*v i*z)))
  weight π (P g.a f₁ * P g.b f₂) (P g.e (P g.c f₃ * P g.d f₄))

open MeasureTheory ProbabilityTheory Set

def average (r : Rates) (f : ℝ → ℝ) :=
  r.p * f 0 + (1-r.p) * (∫ z : ℝ in Ioi 0, gammaPDFReal r.shape 1 z * f z)

end ReversibleGamma
