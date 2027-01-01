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

open ReversibleGamma

namespace ReversibleGammaChallenge

open Real (exp)
open MeasureTheory ProbabilityTheory Set

theorem gamma_survival (p α t : ℝ) (ha : 0 < α) (ht : 0 ≤ t) :
    p + (1-p) * (∫ x : ℝ in Ioi 0, gammaPDFReal α 1 x * exp (-(t*x))) = survival p α t := by
  sorry

theorem forestLength_is_cut_sum (g : Geometry) (j : Part) :
    forestLength g j = ∑ i : Fin 5, if required j i then ![g.a,g.b,g.c,g.d,g.e] i else 0 := by
  sorry

theorem cumulative_is_connectivity (w : Part → ℝ) (j : Part) :
    cumulative w j = ∑ k : Part, if refines j k then w k else 0 := by
  sorry

theorem partitions_complete : ∀ v : Leaf → Leaf, (∀ l, v l ≤ l ∧ v (v l) = v l) →
    ∃ j, rep j = v := by
  sorry

theorem siteLaw_injective {S : Type*} [DecidableEq S] [Fintype S] (colors : Fin 3 ↪ S) (π ρ : S → ℝ) (hp : ∀ z, 0 < π z)
    (hπ : ∑ z, π z = 1) (hρ : ∑ z, ρ z = 1) (r k : Rates) (g h : Geometry) (s t : Split)
    (hs : Canonical g s) (ht : Canonical h t) (eq : siteLaw π r g s = siteLaw ρ k h t) :
    π = ρ ∧ s = t ∧ r = k ∧ g = h := by
  sorry

theorem readings_injective (r s : Rates) (g k : Geometry) (h : readings r g = readings s k) :
    r = s ∧ g = k := by
  sorry

theorem spectral_rates (r s : Rates) {x y X Y u v U V : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hX : x < X) (hY : y ≤ Y)
    (hu : 0 < u) (hv : 0 < v) (hU : u < U) (hV : v ≤ V)
    (h : spectralTriple r x y = spectralTriple s u v)
    (H : spectralTriple r X Y = spectralTriple s U V) :
    r.p = s.p ∧ r.shape = s.shape := by
  sorry

theorem fourth_moment {Ω I : Type*} [Fintype Ω] [Fintype I]
    (π : Ω → ℝ) (U : I → Ω → ℝ) (v : I → ℝ)
    (hu : Modes π U) (hv : ∀ i, 0 ≤ v i)
    (r : Rates) (g : Geometry) (i j k l : I) :
    average r (prune π U v g (U i) (U j) (U k) (U l)) =
      ∑ m, weight π (U i * U j) (U m) * weight π (U k * U l) (U m) *
        survival r.p r.shape (g.a*v i + g.b*v j + g.c*v k + g.d*v l + g.e*v m) := by
  sorry

theorem mode_overlap {Ω I J : Type*} [Fintype Ω] [Fintype I] [Fintype J]
    (π : Ω → ℝ) (U : I → Ω → ℝ) (V : J → Ω → ℝ) (v : I → ℝ) (w : J → ℝ)
    (hu : Modes π U) (hz : Modes π V)
    (obs : action π U v = action π V w) (i : I) (j : J)
    (hn : weight π (U i) (V j) ≠ 0) : v i = w j := by
  sorry

theorem pair_identification {Ω I J : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype I] [Fintype J]
    (π : Ω → ℝ) (U : I → Ω → ℝ) (V : J → Ω → ℝ) (v : I → ℝ) (w : J → ℝ)
    (r : Rates) (d e : ℝ) (hd : 0 < d) (he : 0 < e)
    (hv : ∀ i, 0 ≤ v i) (hw : ∀ j, 0 ≤ w j)
    (hu : Modes π U) (hz : Modes π V)
    (nv : meanDiagonal π (action π U v) = 1) (nw : meanDiagonal π (action π V w) = 1)
    (obs : pairTransition π U v r d = pairTransition π V w r e) :
    d = e ∧ action π U v = action π V w := by
  sorry

theorem common_modes {Ω I J : Type*} [Fintype Ω] [Fintype I] [Fintype J]
    (π : Ω → ℝ) (U : I → Ω → ℝ) (V : J → Ω → ℝ) (v : I → ℝ) (w : J → ℝ)
    (r s : Rates) (d e : ℝ) (hd : 0 < d) (he : 0 < e)
    (hv : ∀ i, 0 ≤ v i) (hw : ∀ j, 0 ≤ w j)
    (hu : Modes π U) (hz : Modes π V)
    (obs : pairTransition π U v r d = pairTransition π V w s e) :
    ∃ z : I → ℝ, (∀ i, ∃ j, z i = w j) ∧ (∀ j, ∃ i, z i = w j) ∧
      (∀ i k, v i < v k ↔ z i < z k) ∧
      (∀ h : ℝ → ℝ, action π U (h ∘ z) = action π V (h ∘ w)) ∧
      (∀ i, survival r.p r.shape (d * v i) = survival s.p s.shape (e * z i)) := by
  sorry

theorem pair_grid_identification {Ω I J X : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype I] [Fintype J]
    (π : Ω → ℝ) (U : I → Ω → ℝ) (V : J → Ω → ℝ) (v : I → ℝ) (w : J → ℝ)
    (r s : Rates) (d e : X → ℝ) (hd : ∀ x, 0 < d x) (he : ∀ x, 0 < e x)
    (hv : ∀ i, 0 ≤ v i) (hw : ∀ j, 0 ≤ w j)
    (hu : Modes π U) (hz : Modes π V)
    (nv : meanDiagonal π (action π U v) = 1) (nw : meanDiagonal π (action π V w) = 1)
    (rich : ((∃ i j, 0 < v i ∧ v i < v j) ∧ (∃ x y z, d x < d y ∧ d y < d z)) ∨
      ((∃ i j k, 0 < v i ∧ v i < v j ∧ v j < v k) ∧ (∃ x y, d x < d y)))
    (obs : ∀ x, pairTransition π U v r (d x) = pairTransition π V w s (e x)) :
    r = s ∧ action π U v = action π V w ∧ d = e := by
  sorry

theorem same_state_distance {Ω I : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype I]
    (π : Ω → ℝ) (U : I → Ω → ℝ) (v : I → ℝ) (r : Rates) (a : Ω) (d e : ℝ)
    (ha : 0 < π a) (hv : ∀ i, 0 ≤ v i) (hd : 0 ≤ d) (he : 0 ≤ e)
    (witness : ∃ i, 0 < v i ∧ U i a ≠ 0)
    (obs : π a * pairTransition π U v r d (fun x => if x = a then 1 else 0) a =
      π a * pairTransition π U v r e (fun x => if x = a then 1 else 0) a) :
    d = e := by
  sorry

theorem same_state_witness {Ω I : Type*} [Fintype Ω] [DecidableEq Ω] [Nontrivial Ω]
    [Fintype I] {π : Ω → ℝ} {U : I → Ω → ℝ} {v : I → ℝ} (a : Ω)
    (hu : Modes π U) (hv : ∀ i, 0 ≤ v i) (hz : ∀ i, v i = 0 → ∀ x y, U i x = U i y) :
    ∃ i, 0 < v i ∧ U i a ≠ 0 := by
  sorry

theorem tricolor_mixture {S : Type*} [DecidableEq S]
    (colors : Fin 3 ↪ S) (π : S → ℝ) (hp : ∀ x, 0 < π x) (v w : Part → ℝ)
    (missing : ∃ s : Split, v (displayedPart s) = w (displayedPart s))
    (eq : colorMix π v = colorMix π w) : v = w := by
  sorry

theorem tied_cherry {a b c d e s l : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (he : 0 < e) (hl : s < l)
    (ab : a+b = s ∨ a+b = l) (cd : c+d = s ∨ c+d = l)
    (ac : a+c+e = s ∨ a+c+e = l) (ad : a+d+e = s ∨ a+d+e = l)
    (bd : b+d+e = s ∨ b+d+e = l) :
    (c = d ∧ c+d = s ∧ d ≤ b ∧ b ≤ e+d ∧ b+e+d = l) ∨
    (a = b ∧ a+b = s ∧ b ≤ d ∧ d ≤ e+b ∧ d+e+b = l) := by
  sorry

theorem grid_rates (r s : Rates) {x y z u v w A B : ℝ}
    (hx : 0 < x) (hy : x < y) (hz : y < z) (hu : 0 < u) (hv : u < v) (hw : v < w)
    (ha : 1 < A) (hb : 1 < B)
    (e₁ : ratePair r A x = ratePair s B u) (e₂ : ratePair r A y = ratePair s B v)
    (e₃ : ratePair r A z = ratePair s B w) : r = s := by
  sorry

theorem simple_separation {Ω I : Type*} [Fintype Ω] [Fintype I] [Nontrivial I]
    (π w : Ω → ℝ) (f : I → Ω → ℝ) (s b : I → ℝ) (d t u : ℝ)
    (hπ : ∀ x, 0 < π x) (hw : w ≠ 0)
    (norm : ∀ i, weight π (f i) (f i) = 1)
    (orth : ∀ i j, i ≠ j → weight π (f i) (f j) = 0)
    (sq : ∀ x, w x ^ 2 = 1 + ∑ i, s i * f i x)
    (mult : ∀ i x, w x * f i x = s i * w x + b i * f i x)
    (hs : ∃ i, s i ≠ 0)
    (cross : ∀ i j, i ≠ j → u * weight π (f i * f j) (f i * f j) = 0)
    (pair : ∀ i j, d + b i * b j * t + u * weight π (rest w (f i) (b i))
      (rest w (f j) (b j)) = 0) :
    d = 0 ∧ u = 0 ∧ ∃ i j, i ≠ j ∧ f i * f j ≠ 0 := by
  sorry

theorem multiple_separation {Ω : Type*} [Fintype Ω]
    (π : Ω → ℝ) (E F : Submodule ℝ (Ω → ℝ)) (d t u q : ℝ)
    (hπ : ∀ x, 0 < π x)
    (basis : ∃ v ∈ F, ∃ w ∈ F, weight π v v = 1 ∧ weight π w w = 1 ∧ weight π v w = 0)
    (prod : ∀ v ∈ F, ∀ w ∈ F, centered π v w ∈ E)
    (pureEq : ∀ v ∈ F, ∀ w ∈ F, d * weight π v w ^ 2 +
      t * weight π (centered π v w) (centered π v w) = 0)
    (mixedEq : ∀ v ∈ F, ∀ w ∈ F, ∀ x ∈ E, ∀ y ∈ E,
      u * weight π v w * weight π x y + q * weight π (centered π v w) (x * y) = 0) :
    d = 0 ∧ u = 0 := by
  sorry

theorem ternary_rates (r s : Rates) (g k : Fork) (ρ κ : ℝ)
    (hn : κ = 0 → ρ ≠ 0) (hg : κ = 0 → g.m < g.n) (hk : κ = 0 → k.m < k.n)
    (eq : forkData ρ κ r g = forkData ρ κ s k) : r = s := by
  sorry

theorem tripod_collision {Ω : Type*} [DecidableEq Ω] (π : Ω → ℝ) :
    tripodCell π ⟨31/76, 1, by norm_num, by norm_num, by norm_num⟩ (19/7) =
    tripodCell π ⟨7/16, 2, by norm_num, by norm_num, by norm_num⟩ 1 := by
  sorry

theorem binary_collision :
    signs ⟨3/11, 1, by norm_num, by norm_num, by norm_num⟩ (11/5) =
    signs ⟨1/3, 2, by norm_num, by norm_num, by norm_num⟩ 1 := by
  sorry

theorem separateLaw_injective {S : Type*} [Fintype S] [DecidableEq S] (colors : Fin 3 ↪ S) (π ρ η ξ : S → ℝ) (hp : ∀ x, 0 < π x)
    (hπ : ∑ z, π z = 1) (hρ : ∑ z, ρ z = 1) (r k : Rates) (g h : Geometry) (s t : Split)
    (hs : Canonical g s) (ht : Canonical h t) (eq : separateLaw π η r g s = separateLaw ρ ξ k h t) :
    π = ρ ∧ s = t ∧ r = k ∧ g = h ∧ (r.p ≠ 0 → η = ξ) := by
  sorry

theorem quartet_and_pairs {S : Type*} [Fintype S] [DecidableEq S] {X : Type*} (colors : Fin 3 ↪ S) (π ρ η ξ : S → ℝ)
    (hp : ∀ x, 0 < π x) (hπ : ∑ z, π z = 1) (hρ : ∑ z, ρ z = 1)
    (r k : Rates) (g h : Geometry) (s t : Split) (hs : Canonical g s) (ht : Canonical h t)
    (eq : separateLaw π η r g s = separateLaw ρ ξ k h t)
    (D E : X → X → ℝ) (hD : ∀ i j, 0 ≤ D i j) (hE : ∀ i j, 0 ≤ E i j)
    (pairs : ∀ i j, pairOff π r (colors 0) (colors 1) (D i j) =
      pairOff ρ k (colors 0) (colors 1) (E i j)) :
    π = ρ ∧ r = k ∧ D = E ∧ (r.p ≠ 0 → η = ξ) := by
  sorry

end ReversibleGammaChallenge
