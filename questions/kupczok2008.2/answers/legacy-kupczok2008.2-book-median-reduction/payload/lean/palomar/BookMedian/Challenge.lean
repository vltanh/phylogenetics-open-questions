import Mathlib

/-! Independent statement challenge. Intentional theorem placeholders only. -/

noncomputable section
open scoped BigOperators InnerProductSpace

namespace BookMedianChallenge

variable {E V I K : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]

abbrev Pair (E V : Type*) := WithLp 2 (E × V)

def pair (x : E) (y : V) : Pair E V := WithLp.toLp 2 (x, y)

def pairNorm (x : E) (y : V) : ℝ := ‖pair x y‖

structure Sample (E V I K : Type*) where
  weight : I → ℝ
  spine : I → E
  normal : I → V
  page : I → K

def NonnegativeWeights (D : Sample E V I K) : Prop := ∀ i, 0 ≤ D.weight i

def radius (D : Sample E V I K) (x₀ : E) (i : I) : ℝ :=
  pairNorm (x₀ - D.spine i) (D.normal i)

def distance [DecidableEq K] (D : Sample E V I K) (j : K)
    (x : E) (y : V) (i : I) : ℝ :=
  if D.page i = j then pairNorm (x - D.spine i) (y - D.normal i)
  else pairNorm (x - D.spine i) (‖y‖ + ‖D.normal i‖)

def loss [Fintype I] [DecidableEq K] (D : Sample E V I K)
    (j : K) (x : E) (y : V) : ℝ := ∑ i, D.weight i * distance D j x y i

def spineLoss [Fintype I] (D : Sample E V I K) (x : E) : ℝ :=
  ∑ i, D.weight i * radius D x i

def atomMass [Fintype I] (D : Sample E V I K) (x₀ : E) : ℝ :=
  ∑ i, if radius D x₀ i = 0 then D.weight i else 0

def tangent [Fintype I] (D : Sample E V I K) (x₀ : E) : E :=
  ∑ i, (D.weight i / radius D x₀ i) • (x₀ - D.spine i)

def pageVector [Fintype I] [DecidableEq K]
    (D : Sample E V I K) (x₀ : E) (j : K) : V :=
  ∑ i, if D.page i = j then (D.weight i / radius D x₀ i) • D.normal i else 0

def pageMass [Fintype I] [DecidableEq K]
    (D : Sample E V I K) (x₀ : E) (j : K) : ℝ :=
  ∑ i, if D.page i = j then D.weight i / radius D x₀ i * ‖D.normal i‖ else 0

def totalMass [Fintype I] (D : Sample E V I K) (x₀ : E) : ℝ :=
  ∑ i, D.weight i / radius D x₀ i * ‖D.normal i‖

def outsideMass [Fintype I] [DecidableEq K]
    (D : Sample E V I K) (x₀ : E) (j : K) : ℝ :=
  totalMass D x₀ - pageMass D x₀ j

def slope [Fintype I] [DecidableEq K]
    (D : Sample E V I K) (x₀ : E) (j : K) : ℝ :=
  outsideMass D x₀ j - ‖pageVector D x₀ j‖

def curvatureCharge [Fintype I] (D : Sample E V I K) (x₀ : E) : ℝ :=
  ∑ i, D.weight i / (2 * radius D x₀ i)

def linearTerm [DecidableEq K] (D : Sample E V I K) (x₀ : E) (j : K)
    (u : E) (v : V) (i : I) : ℝ :=
  D.weight i / radius D x₀ i * (⟪x₀ - D.spine i, u⟫_ℝ +
    if D.page i = j then -⟪D.normal i, v⟫_ℝ else ‖D.normal i‖ * ‖v‖)

def pageCertificate [Fintype I] [DecidableEq K]
    (D : Sample E V I K) (x₀ : E) (j : K) : Prop :=
  pairNorm (tangent D x₀) (min (slope D x₀ j) 0) ≤ atomMass D x₀

def IsSpineMedian [Fintype I] (D : Sample E V I K) (x₀ : E) : Prop :=
  ∀ x, spineLoss D x₀ ≤ spineLoss D x

def IsMedian [Fintype I] [DecidableEq K]
    (D : Sample E V I K) (j : K) (x : E) (y : V) : Prop :=
  ∀ k u v, loss D j x y ≤ loss D k u v

def coneObjective [Fintype I] [DecidableEq K] (D : Sample E V I K)
    (j : K) (x : E) (y : V) (r : ℝ) : ℝ :=
  ∑ i, D.weight i * (if D.page i = j then pairNorm (x - D.spine i) (y - D.normal i)
    else pairNorm (x - D.spine i) (r + ‖D.normal i‖))

def ConeFeasible [Fintype I] [DecidableEq K] (D : Sample E V I K)
    (j : K) (x : E) (y : V) (r : ℝ) (z : I → ℝ) : Prop :=
  ‖y‖ ≤ r ∧ ∀ i, (if D.page i = j then pairNorm (x - D.spine i) (y - D.normal i)
    else pairNorm (x - D.spine i) (r + ‖D.normal i‖)) ≤ z i

def DualFeasible [Fintype I] [DecidableEq K] (D : Sample E V I K)
    (j : K) (α : I → E) (β : I → V) (γ : I → ℝ) : Prop :=
  (∀ i, if D.page i = j then pairNorm (α i) (β i) ≤ D.weight i
    else pairNorm (α i) (γ i) ≤ D.weight i) ∧
  (∑ i, α i) = 0 ∧
  ‖∑ i, if D.page i = j then β i else 0‖ ≤ ∑ i, if D.page i = j then 0 else γ i

def dualValue [Fintype I] [DecidableEq K] (D : Sample E V I K)
    (j : K) (α : I → E) (β : I → V) (γ : I → ℝ) : ℝ :=
  ∑ i, (-⟪α i, D.spine i⟫_ℝ +
    (if D.page i = j then -⟪β i, D.normal i⟫_ℝ else γ i * ‖D.normal i‖))

end BookMedianChallenge
end

noncomputable section
open scoped BigOperators
namespace BookMedianChallenge.Global

variable {E I : Type*} [Fintype E] [Fintype I]

abbrev Vec (E : Type*) := E → ℝ

def eNorm (x : Vec E) : ℝ := Real.sqrt (∑ e, (x e) ^ 2)

def Admissible (bad : E → E → Prop) (x : Vec E) : Prop :=
  (∀ e, 0 ≤ x e) ∧ ∀ e f, bad e f → x e = 0 ∨ x f = 0

def SegmentCompatible (bad : E → E → Prop) (x y : Vec E) : Prop :=
  ∀ e f, bad e f → (x e = 0 ∧ y e = 0) ∨ (x f = 0 ∧ y f = 0)

structure Walk (bad : E → E → Prop) (n : ℕ) where
  vertex : Fin (n + 1) → Vec E
  nonneg : ∀ t e, 0 ≤ vertex t e
  compatible : ∀ t : Fin n,
    SegmentCompatible bad (vertex t.castSucc) (vertex t.succ)

def Walk.start {bad : E → E → Prop} {n : ℕ} (p : Walk bad n) : Vec E := p.vertex 0

def Walk.finish {bad : E → E → Prop} {n : ℕ} (p : Walk bad n) : Vec E :=
  p.vertex (Fin.last n)

def Walk.length {bad : E → E → Prop} {n : ℕ} (p : Walk bad n) : ℝ :=
  ∑ t : Fin n, eNorm (p.vertex t.succ - p.vertex t.castSucc)

def pathLengths (bad : E → E → Prop) (x y : Vec E) : Set ℝ :=
  {r | ∃ n, ∃ p : Walk bad n, p.start = x ∧ p.finish = y ∧ p.length = r}

def intrinsic (bad : E → E → Prop) (x y : Vec E) : ℝ :=
  sInf (pathLengths bad x y)

def clip (M x : Vec E) : Vec E := fun e => min (x e) (M e)

def InBox (M x : Vec E) : Prop := ∀ e, 0 ≤ x e ∧ x e ≤ M e

def medianLoss (bad : E → E → Prop) (data : I → Vec E) (weight : I → ℝ)
    (x : Vec E) : ℝ := ∑ i, weight i * intrinsic bad x (data i)

def IsGlobalMedian (bad : E → E → Prop) (data : I → Vec E) (weight : I → ℝ)
    (x : Vec E) : Prop :=
  Admissible bad x ∧ ∀ y, Admissible bad y →
    medianLoss bad data weight x ≤ medianLoss bad data weight y

/-- Published geometric input, with zero-length padding included.  It has no
optimal-median or conic-feasibility assertion. -/
def ShortGeodesics (bad : E → E → Prop) (L : ℕ) : Prop :=
  ∀ x y, Admissible bad x → Admissible bad y →
    ∃ p : Walk bad L, p.start = x ∧ p.finish = y ∧
      p.length = intrinsic bad x y

abbrev Var (E I : Type*) (L : ℕ) :=
  E ⊕ ((I × Fin (L + 1) × E) ⊕ (I × Fin L))

abbrev State (E I : Type*) (L : ℕ) := Var E I L → ℝ

abbrev Masks (E I : Type*) (L : ℕ) := I → Fin L → E → Bool

def center {L : ℕ} (s : State E I L) : Vec E := fun e => s (.inl e)

def node {L : ℕ} (s : State E I L) (i : I) (t : Fin (L + 1)) : Vec E :=
  fun e => s (.inr (.inl (i, t, e)))

def tau {L : ℕ} (s : State E I L) (i : I) (t : Fin L) : ℝ :=
  s (.inr (.inr (i, t)))

/-- Rational for rational input, including the zero-data case. -/
def legCap (M : Vec E) : ℝ := 1 + ∑ e, (M e) ^ 2

def variableCap (M : Vec E) (L : ℕ) : Var E I L → ℝ
  | .inl e => M e
  | .inr (.inl (_, _, e)) => M e
  | .inr (.inr _) => legCap M

def maskCap (M : Vec E) (z : E → Bool) (e : E) : ℝ :=
  if z e then M e else 0

structure Feasible (bad : E → E → Prop) (data : I → Vec E) (M : Vec E)
    (L : ℕ) (z : Masks E I L) (s : State E I L) : Prop where
  bounded : ∀ v, 0 ≤ s v ∧ s v ≤ variableCap M L v
  masks : ∀ i t e f, bad e f → z i t e = false ∨ z i t f = false
  first : ∀ i, node s i 0 = center s
  last : ∀ i, node s i (Fin.last L) = data i
  left : ∀ i t e, node s i t.castSucc e ≤ maskCap M (z i t) e
  right : ∀ i t e, node s i t.succ e ≤ maskCap M (z i t) e
  soc : ∀ i t, eNorm (node s i t.succ - node s i t.castSucc) ≤ tau s i t

def objective {L : ℕ} (weight : I → ℝ) (s : State E I L) : ℝ :=
  ∑ i, weight i * ∑ t, tau s i t

def ProgramSet (bad : E → E → Prop) (data : I → Vec E) (M : Vec E)
    (L : ℕ) : Set (State E I L) := {s | ∃ z, Feasible bad data M L z s}

end BookMedianChallenge.Global
end

noncomputable section
open scoped BigOperators InnerProductSpace
namespace BookMedianChallenge

section
variable {E V I K : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [Fintype I] [DecidableEq K]
/- Lemma 6 -/
theorem norm_support (z d : E) (hz : 0 < ‖z‖) :
    ‖z‖ + ⟪z, d⟫_ℝ / ‖z‖ ≤ ‖z + d‖ := by
  sorry

/- Lemma 6 -/
theorem norm_quadratic_upper (z d : E) (hz : 0 < ‖z‖) :
    ‖z + d‖ ≤ ‖z‖ + ⟪z, d⟫_ℝ / ‖z‖ + ‖d‖ ^ 2 / (2 * ‖z‖) := by
  sorry

end

section
variable {E V I K : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [Fintype I] [DecidableEq K]
/- Lemma 7 -/
theorem loss_lower (D : Sample E V I K) (hw : NonnegativeWeights D)
    (x₀ u : E) (j : K) (v : V) :
    spineLoss D x₀ + ⟪tangent D x₀, u⟫_ℝ - ⟪pageVector D x₀ j, v⟫_ℝ +
      outsideMass D x₀ j * ‖v‖ + atomMass D x₀ * pairNorm u v ≤
      loss D j (x₀ + u) v := by
  sorry

/- Lemma 7 -/
theorem loss_upper (D : Sample E V I K) (hw : NonnegativeWeights D)
    (x₀ u : E) (j : K) (v : V) :
    loss D j (x₀ + u) v ≤
      spineLoss D x₀ + ⟪tangent D x₀, u⟫_ℝ - ⟪pageVector D x₀ j, v⟫_ℝ +
      outsideMass D x₀ j * ‖v‖ + atomMass D x₀ * pairNorm u v +
      curvatureCharge D x₀ * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  sorry

end

section
variable {E V I K : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [Fintype I] [DecidableEq K]
/- Theorem 8 -/
theorem spine_optimality_iff (D : Sample E V I K) (hw : NonnegativeWeights D)
    (j : K) (x₀ : E) :
    IsSpineMedian D x₀ ↔ ‖tangent D x₀‖ ≤ atomMass D x₀ := by
  sorry

end

section
variable {E V I K : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [Fintype I] [DecidableEq K]
/- Theorem 9 -/
theorem page_improvement_iff (D : Sample E V I K) (hw : NonnegativeWeights D)
    (x₀ : E) (hg : ‖tangent D x₀‖ ≤ atomMass D x₀) (j : K) :
    (∃ x : E, ∃ y : V, loss D j x y < spineLoss D x₀) ↔
      ¬pageCertificate D x₀ j := by
  sorry

end

section
variable {E V I K : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [Fintype I] [DecidableEq K]
/- Theorem 9 -/
theorem pageCertificate_iff_scalar (D : Sample E V I K) (hw : NonnegativeWeights D)
    (x₀ : E) (hg : ‖tangent D x₀‖ ≤ atomMass D x₀) (j : K) :
    pageCertificate D x₀ j ↔
      -Real.sqrt (atomMass D x₀ ^ 2 - ‖tangent D x₀‖ ^ 2) ≤ slope D x₀ j := by
  sorry

/- Theorem 9 -/
theorem certificate_failure_unique (D : Sample E V I K) (hw : NonnegativeWeights D)
    (x₀ : E) (hg : ‖tangent D x₀‖ ≤ atomMass D x₀) {j k : K}
    (hj : ¬pageCertificate D x₀ j) (hk : ¬pageCertificate D x₀ k) : j = k := by
  sorry

end

section
variable {E V I K : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [Fintype I] [DecidableEq K]
/- Theorem 10 -/
theorem all_certified_spine_median (D : Sample E V I K) (hw : NonnegativeWeights D)
    (x₀ : E) (j : K) (hc : ∀ k, pageCertificate D x₀ k) :
    IsMedian D j x₀ 0 := by
  sorry

/- Theorem 10 -/
theorem one_page_reduction (D : Sample E V I K) (hw : NonnegativeWeights D)
    (x₀ : E) (hg : ‖tangent D x₀‖ ≤ atomMass D x₀) (j : K)
    (hj : ¬pageCertificate D x₀ j) (x : E) (y : V)
    (hmin : ∀ u v, loss D j x y ≤ loss D j u v) : IsMedian D j x y := by
  sorry

/- Theorem 10 -/
theorem global_median_in_failed_page (D : Sample E V I K) (hw : NonnegativeWeights D)
    (x₀ : E) (hg : ‖tangent D x₀‖ ≤ atomMass D x₀) (j : K)
    (hj : ¬pageCertificate D x₀ j) (k : K) (x : E) (y : V)
    (hm : IsMedian D k x y) : k = j := by
  sorry

end

section
variable {E V I K : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [Fintype I] [DecidableEq K]
/- Theorem 11 -/
theorem exact_cone_lift (D : Sample E V I K) (j : K) (x : E) (y : V) :
    ConeFeasible D j x y ‖y‖ (distance D j x y) ∧
      (∑ i, D.weight i * distance D j x y i) = loss D j x y := by
  sorry

/- Theorem 11 -/
theorem cone_program_equivalence (D : Sample E V I K) (hw : NonnegativeWeights D)
    (j : K) (x : E) (y : V) :
    (∀ u v, loss D j x y ≤ loss D j u v) ↔
    (∀ u v r z, ConeFeasible D j u v r z → loss D j x y ≤ ∑ i, D.weight i * z i) := by
  sorry

end

section
variable {E V I K : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [Fintype I] [DecidableEq K]
/- Theorem 12 -/
theorem weak_duality (D : Sample E V I K) (j : K)
    (α : I → E) (β : I → V) (γ : I → ℝ)
    (hf : DualFeasible D j α β γ) (x : E) (y : V) :
    dualValue D j α β γ ≤ loss D j x y := by
  sorry

/- Theorem 12 -/
theorem exact_dual_optimum (D : Sample E V I K) (j : K)
    (α : I → E) (β : I → V) (γ : I → ℝ)
    (hf : DualFeasible D j α β γ) (x : E) (y : V)
    (heq : loss D j x y = dualValue D j α β γ) :
    ∀ u v, loss D j x y ≤ loss D j u v := by
  sorry

end

section
variable {E V I K : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [Fintype I] [DecidableEq K]
/- Corollary 13 -/
theorem page_gap (D : Sample E V I K) (hw : NonnegativeWeights D)
    (x₀ : E) (j : K) (x : E) (y : V) :
    spineLoss D x₀ + (atomMass D x₀ -
      pairNorm (tangent D x₀) (min (slope D x₀ j) 0)) * pairNorm (x - x₀) y ≤
      loss D j x y := by
  sorry

/- Corollary 13 -/
theorem strict_certificate_unique (D : Sample E V I K) (hw : NonnegativeWeights D)
    (x₀ : E) (j : K)
    (hc : pairNorm (tangent D x₀) (min (slope D x₀ j) 0) < atomMass D x₀)
    (x : E) (y : V) (heq : loss D j x y = spineLoss D x₀) :
    x = x₀ ∧ y = 0 := by
  sorry

end

section
variable {E V : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {d m I K : Type*} [Fintype d] [Fintype m] [Fintype I] [DecidableEq K]
/-- Coordinatewise positive-part projection in Euclidean, not sup-norm, coordinates. -/
def positivePart {q : Type*} (x : EuclideanSpace ℝ q) : EuclideanSpace ℝ q :=
  WithLp.toLp 2 (fun i => max (x i) 0)

def InOrthant {q : Type*} (x : EuclideanSpace ℝ q) : Prop := ∀ i, 0 ≤ x i

/- Proposition 14 -/
theorem orthant_loss_clipping
    (D : Sample (EuclideanSpace ℝ d) (EuclideanSpace ℝ m) I K)
    (hw : NonnegativeWeights D) (hx : ∀ i, InOrthant (D.spine i))
    (hy : ∀ i, InOrthant (D.normal i)) (j : K)
    (x : EuclideanSpace ℝ d) (y : EuclideanSpace ℝ m) :
    loss D j (positivePart x) (positivePart y) ≤ loss D j x y := by
  sorry

/- Proposition 14 -/
theorem orthant_median_transfer
    (D : Sample (EuclideanSpace ℝ d) (EuclideanSpace ℝ m) I K)
    (hw : NonnegativeWeights D) (hx : ∀ i, InOrthant (D.spine i))
    (hy : ∀ i, InOrthant (D.normal i)) (j : K)
    (x : EuclideanSpace ℝ d) (y : EuclideanSpace ℝ m)
    (hm : IsMedian D j x y) :
    InOrthant (positivePart x) ∧ InOrthant (positivePart y) ∧
      IsMedian D j (positivePart x) (positivePart y) := by
  sorry

end

section
variable {E V I K : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [Fintype I] [DecidableEq K]
/- Proposition 15 -/
theorem restricted_one_page_reduction (D : Sample E V I K) (hw : NonnegativeWeights D)
    (X : Set E) (Y : K → Set V) (x₀ : E) (hx₀ : x₀ ∈ X)
    (hy₀ : ∀ k, (0 : V) ∈ Y k)
    (hg : ‖tangent D x₀‖ ≤ atomMass D x₀) (j : K)
    (hj : ¬pageCertificate D x₀ j) (x : E) (y : V)
    (hmin : ∀ u ∈ X, ∀ v ∈ Y j, loss D j x y ≤ loss D j u v) :
    ∀ k u, u ∈ X → ∀ v, v ∈ Y k → loss D j x y ≤ loss D k u v := by
  sorry

/- Proposition 15 -/
theorem retraction_transfer {T : Type*} (f : T → ℝ) (π : T → T) (s : Set T)
    (hπ : ∀ t, π t ∈ s) (hcontract : ∀ t, f (π t) ≤ f t)
    (m : T) (hmin : ∀ t ∈ s, f m ≤ f t) : ∀ t, f m ≤ f t := by
  sorry

end

end BookMedianChallenge
end

noncomputable section
open scoped BigOperators
namespace BookMedianChallenge.Global
variable {E I : Type*} [Fintype E] [Fintype I]
variable {bad : E → E → Prop} {data : I → Vec E} {M : Vec E} {L : ℕ}
variable {weight : I → ℝ} {z : Masks E I L} {s : State E I L}

def trimMasks {L : ℕ} (M : Vec E) (z : Masks E I L) : Masks E I L := by
  classical
  exact fun i t e => if M e = 0 then false else z i t e

def axisDot (g x : Vec E) : ℝ := ∑ e, g e * x e

def CompatibleAxes (bad : E → E → Prop) (S : Finset E) : Prop :=
  ∀ e ∈ S, ∀ f ∈ S, ¬ bad e f

def AxisDualFeasible (bad : E → E → Prop) (weight : I → ℝ) (g : I → Vec E) : Prop :=
  (∀ e, ∑ i, g i e = 0) ∧
    ∀ i S, CompatibleAxes bad S → ∑ e ∈ S, (g i e) ^ 2 ≤ (weight i) ^ 2

def axisDualValue (data : I → Vec E) (g : I → Vec E) : ℝ :=
  -(∑ i, axisDot (g i) (data i))

/- Theorem 1 -/
theorem clip_segment_contraction (M x y : Vec E) :
    eNorm (clip M y - clip M x) ≤ eNorm (y - x) := by
  sorry

/- Theorem 1 -/
theorem clip_admissible {M x : Vec E} (hM : ∀ e, 0 ≤ M e)
    (hx : Admissible bad x) : Admissible bad (clip M x) := by
  sorry

/- Theorem 1 -/
theorem clip_intrinsic {M x y : Vec E} (hM : ∀ e, 0 ≤ M e)
    (hx : Admissible bad x) (hy : Admissible bad y) :
    intrinsic bad (clip M x) (clip M y) ≤ intrinsic bad x y := by
  sorry

/- Theorem 1 -/
theorem clip_loss {M x : Vec E} {data : I → Vec E} {weight : I → ℝ}
    (hM : ∀ e, 0 ≤ M e) (hx : Admissible bad x)
    (hd : ∀ i, Admissible bad (data i)) (hb : ∀ i, InBox M (data i))
    (hw : ∀ i, 0 ≤ weight i) :
    medianLoss bad data weight (clip M x) ≤ medianLoss bad data weight x := by
  sorry

/- Theorem 1 -/
theorem bounded_geodesic (short : ShortGeodesics bad L)
    (hM : ∀ e, 0 ≤ M e) {x y : Vec E}
    (hx : Admissible bad x) (hy : Admissible bad y)
    (hxb : InBox M x) (hyb : InBox M y) :
    ∃ p : Walk bad L, p.start = x ∧ p.finish = y ∧
      p.length = intrinsic bad x y ∧ ∀ t, InBox M (p.vertex t) := by
  sorry

/- Lemma 2 -/
theorem eNorm_box_bound {M x y : Vec E} (hx : InBox M x) (hy : InBox M y) :
    eNorm (y - x) ≤ legCap M := by
  sorry

/- Lemma 2 -/
theorem soc_squared_iff (x : Vec E) (r : ℝ) :
    eNorm x ≤ r ↔ 0 ≤ r ∧ (∑ e, (x e) ^ 2) ≤ r ^ 2 := by
  sorry

/- Lemma 2 -/
theorem segment_mask_iff {bad : E → E → Prop} {M x y : Vec E}
    (hx : InBox M x) (hy : InBox M y) :
    SegmentCompatible bad x y ↔ ∃ z : E → Bool,
      (∀ e f, bad e f → z e = false ∨ z f = false) ∧
      (∀ e, x e ≤ maskCap M z e) ∧ (∀ e, y e ≤ maskCap M z e) := by
  sorry

/- Theorem 3 -/
theorem feasible_center_admissible [Nonempty I] (hL : 0 < L)
    (h : Feasible bad data M L z s) : Admissible bad (center s) := by
  sorry

/- Theorem 3 -/
theorem program_sound {weight : I → ℝ} (hw : ∀ i, 0 ≤ weight i)
    (h : Feasible bad data M L z s) :
    medianLoss bad data weight (center s) ≤ objective weight s := by
  sorry

/- Theorem 3 -/
theorem program_complete (short : ShortGeodesics bad L)
    (hM : ∀ e, 0 ≤ M e) (hd : ∀ i, Admissible bad (data i))
    (hdb : ∀ i, InBox M (data i)) (x : Vec E)
    (hx : Admissible bad x) (hxb : InBox M x) (weight : I → ℝ) :
    ∃ z s, Feasible bad data M L z s ∧ center s = x ∧
      objective weight s = medianLoss bad data weight x := by
  sorry

/- Theorem 3 -/
theorem zero_cap_coordinates (h : Feasible bad data M L z s) (e : E)
    (he : M e = 0) : center s e = 0 ∧ ∀ i t, node s i t e = 0 := by
  sorry

/- Theorem 3 -/
theorem program_isCompact : IsCompact (ProgramSet bad data M L) := by
  sorry

/- Theorem 3 -/
theorem program_minimum_to_median [Nonempty I] (hL : 0 < L)
    (short : ShortGeodesics bad L) (hM : ∀ e, 0 ≤ M e)
    (hd : ∀ i, Admissible bad (data i)) (hdb : ∀ i, InBox M (data i))
    (hw : ∀ i, 0 ≤ weight i) {z : Masks E I L} {s : State E I L}
    (hs : Feasible bad data M L z s)
    (hmin : ∀ z' s', Feasible bad data M L z' s' →
      objective weight s ≤ objective weight s') :
    IsGlobalMedian bad data weight (center s) ∧
      objective weight s = medianLoss bad data weight (center s) := by
  sorry

/- Theorem 3 -/
theorem global_median_exists [Nonempty I] (hL : 0 < L)
    (short : ShortGeodesics bad L) (hM : ∀ e, 0 ≤ M e)
    (hd : ∀ i, Admissible bad (data i)) (hdb : ∀ i, InBox M (data i))
    (hw : ∀ i, 0 ≤ weight i) :
    ∃ z s, Feasible bad data M L z s ∧
      (∀ z' s', Feasible bad data M L z' s' → objective weight s ≤ objective weight s') ∧
      IsGlobalMedian bad data weight (center s) ∧
      objective weight s = medianLoss bad data weight (center s) := by
  sorry

/- Theorem 3 -/
theorem zero_weights_origin (hzero : ∀ i, weight i = 0) :
    IsGlobalMedian bad data weight (0 : Vec E) := by
  sorry

/- Theorem 3 -/
theorem eNorm_delete_zero_columns (keep : E → Prop) [DecidablePred keep]
    (x : Vec E) (hx : ∀ e, ¬ keep e → x e = 0) :
    eNorm (fun e : {e // keep e} => x e) = eNorm x := by
  sorry

/- Theorem 3 -/
theorem trim_zero_masks {bad : E → E → Prop} {data : I → Vec E}
    {M : Vec E} {L : ℕ} {z : Masks E I L} {s : State E I L}
    (h : Feasible bad data M L z s) :
    Feasible bad data M L (trimMasks M z) s := by
  sorry

/- Theorem 4 -/
theorem exact_threshold_iff [Nonempty I] (hL : 0 < L)
    (short : ShortGeodesics bad L) (hM : ∀ e, 0 ≤ M e)
    (hd : ∀ i, Admissible bad (data i)) (hdb : ∀ i, InBox M (data i))
    (hw : ∀ i, 0 ≤ weight i) (q : ℝ) :
    (∃ x, Admissible bad x ∧ medianLoss bad data weight x ≤ q) ↔
      ∃ z s, Feasible bad data M L z s ∧ objective weight s ≤ q := by
  sorry

/- Theorem 4 -/
theorem exact_strict_threshold_iff [Nonempty I] (hL : 0 < L)
    (short : ShortGeodesics bad L) (hM : ∀ e, 0 ≤ M e)
    (hd : ∀ i, Admissible bad (data i)) (hdb : ∀ i, InBox M (data i))
    (hw : ∀ i, 0 ≤ weight i) (q : ℝ) :
    (∃ x, Admissible bad x ∧ medianLoss bad data weight x < q) ↔
      ∃ z s, Feasible bad data M L z s ∧ objective weight s < q := by
  sorry

/- Theorem 4 -/
theorem exact_gap_certificate [Nonempty I] (hL : 0 < L)
    (short : ShortGeodesics bad L) (hM : ∀ e, 0 ≤ M e)
    (hd : ∀ i, Admissible bad (data i)) (hdb : ∀ i, InBox M (data i))
    (hw : ∀ i, 0 ≤ weight i) {z : Masks E I L} {s : State E I L}
    (hs : Feasible bad data M L z s) (q : ℝ)
    (hno : ¬ ∃ z' s', Feasible bad data M L z' s' ∧ objective weight s' < q) :
    (∀ x, Admissible bad x → q ≤ medianLoss bad data weight x) ∧
      medianLoss bad data weight (center s) ≤ objective weight s := by
  sorry

/- Theorem 4 -/
theorem exact_optimum_certificate [Nonempty I] (hL : 0 < L)
    (short : ShortGeodesics bad L) (hM : ∀ e, 0 ≤ M e)
    (hd : ∀ i, Admissible bad (data i)) (hdb : ∀ i, InBox M (data i))
    (hw : ∀ i, 0 ≤ weight i) {z : Masks E I L} {s : State E I L}
    (hs : Feasible bad data M L z s)
    (hno : ¬ ∃ z' s', Feasible bad data M L z' s' ∧
      objective weight s' < objective weight s) :
    IsGlobalMedian bad data weight (center s) ∧
      medianLoss bad data weight (center s) = objective weight s := by
  sorry

/- Theorem 5 -/
theorem axis_dual_lower {bad : E → E → Prop} {data : I → Vec E} {weight : I → ℝ}
    {g : I → Vec E} (hw : ∀ i, 0 ≤ weight i)
    (hd : ∀ i, Admissible bad (data i)) (hg : AxisDualFeasible bad weight g)
    (x : Vec E) (hx : Admissible bad x) :
    axisDualValue data g ≤ medianLoss bad data weight x := by
  sorry

/- Theorem 5 -/
theorem axis_dual_optimum [Nonempty I] {bad : E → E → Prop} {data : I → Vec E}
    {weight : I → ℝ} {M : Vec E} {L : ℕ} {z : Masks E I L} {s : State E I L}
    {g : I → Vec E} (hL : 0 < L) (hw : ∀ i, 0 ≤ weight i)
    (hd : ∀ i, Admissible bad (data i)) (hg : AxisDualFeasible bad weight g)
    (hs : Feasible bad data M L z s) (he : objective weight s = axisDualValue data g) :
    IsGlobalMedian bad data weight (center s) ∧
      medianLoss bad data weight (center s) = objective weight s := by
  sorry

end BookMedianChallenge.Global
end
