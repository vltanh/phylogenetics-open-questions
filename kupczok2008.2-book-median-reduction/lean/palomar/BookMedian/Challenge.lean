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
  ∑ i, -⟪α i, D.spine i⟫_ℝ +
    (if D.page i = j then -⟪β i, D.normal i⟫_ℝ else γ i * ‖D.normal i‖)

end BookMedianChallenge

namespace BookMedianChallenge

/-- Coordinatewise positive-part projection in Euclidean, not sup-norm, coordinates. -/
def positivePart {q : Type*} (x : EuclideanSpace ℝ q) : EuclideanSpace ℝ q :=
  WithLp.toLp 2 (fun i => max (x i) 0)

def InOrthant {q : Type*} (x : EuclideanSpace ℝ q) : Prop := ∀ i, 0 ≤ x i

variable {E V I K d m : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [Fintype I] [DecidableEq K] [Fintype d] [Fintype m]

/- Lemma 1 -/
theorem norm_support (z d : E) (hz : 0 < ‖z‖) :
    ‖z‖ + ⟪z, d⟫_ℝ / ‖z‖ ≤ ‖z + d‖ := by
  sorry

/- Lemma 1 -/
theorem norm_quadratic_upper (z d : E) (hz : 0 < ‖z‖) :
    ‖z + d‖ ≤ ‖z‖ + ⟪z, d⟫_ℝ / ‖z‖ + ‖d‖ ^ 2 / (2 * ‖z‖) := by
  sorry

/- Lemma 2 -/
theorem loss_lower (D : Sample E V I K) (hw : NonnegativeWeights D)
    (x₀ u : E) (j : K) (v : V) :
    spineLoss D x₀ + ⟪tangent D x₀, u⟫_ℝ - ⟪pageVector D x₀ j, v⟫_ℝ +
      outsideMass D x₀ j * ‖v‖ + atomMass D x₀ * pairNorm u v ≤
      loss D j (x₀ + u) v := by
  sorry

/- Lemma 2 -/
theorem loss_upper (D : Sample E V I K) (hw : NonnegativeWeights D)
    (x₀ u : E) (j : K) (v : V) :
    loss D j (x₀ + u) v ≤
      spineLoss D x₀ + ⟪tangent D x₀, u⟫_ℝ - ⟪pageVector D x₀ j, v⟫_ℝ +
      outsideMass D x₀ j * ‖v‖ + atomMass D x₀ * pairNorm u v +
      curvatureCharge D x₀ * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  sorry

/- Theorem 3 -/
theorem spine_optimality_iff (D : Sample E V I K) (hw : NonnegativeWeights D)
    (j : K) (x₀ : E) :
    IsSpineMedian D x₀ ↔ ‖tangent D x₀‖ ≤ atomMass D x₀ := by
  sorry

/- Theorem 4 -/
theorem page_improvement_iff (D : Sample E V I K) (hw : NonnegativeWeights D)
    (x₀ : E) (hg : ‖tangent D x₀‖ ≤ atomMass D x₀) (j : K) :
    (∃ x : E, ∃ y : V, loss D j x y < spineLoss D x₀) ↔
      ¬pageCertificate D x₀ j := by
  sorry

/- Theorem 4 -/
theorem pageCertificate_iff_scalar (D : Sample E V I K) (hw : NonnegativeWeights D)
    (x₀ : E) (hg : ‖tangent D x₀‖ ≤ atomMass D x₀) (j : K) :
    pageCertificate D x₀ j ↔
      -Real.sqrt (atomMass D x₀ ^ 2 - ‖tangent D x₀‖ ^ 2) ≤ slope D x₀ j := by
  sorry

/- Theorem 4 -/
theorem certificate_failure_unique (D : Sample E V I K) (hw : NonnegativeWeights D)
    (x₀ : E) (hg : ‖tangent D x₀‖ ≤ atomMass D x₀) {j k : K}
    (hj : ¬pageCertificate D x₀ j) (hk : ¬pageCertificate D x₀ k) : j = k := by
  sorry

/- Theorem 5 -/
theorem all_certified_spine_median (D : Sample E V I K) (hw : NonnegativeWeights D)
    (x₀ : E) (j : K) (hc : ∀ k, pageCertificate D x₀ k) :
    IsMedian D j x₀ 0 := by
  sorry

/- Theorem 5 -/
theorem one_page_reduction (D : Sample E V I K) (hw : NonnegativeWeights D)
    (x₀ : E) (hg : ‖tangent D x₀‖ ≤ atomMass D x₀) (j : K)
    (hj : ¬pageCertificate D x₀ j) (x : E) (y : V)
    (hmin : ∀ u v, loss D j x y ≤ loss D j u v) : IsMedian D j x y := by
  sorry

/- Theorem 5 -/
theorem global_median_in_failed_page (D : Sample E V I K) (hw : NonnegativeWeights D)
    (x₀ : E) (hg : ‖tangent D x₀‖ ≤ atomMass D x₀) (j : K)
    (hj : ¬pageCertificate D x₀ j) (k : K) (x : E) (y : V)
    (hm : IsMedian D k x y) : k = j := by
  sorry

/- Theorem 6 -/
theorem exact_cone_lift (D : Sample E V I K) (j : K) (x : E) (y : V) :
    ConeFeasible D j x y ‖y‖ (distance D j x y) ∧
      (∑ i, D.weight i * distance D j x y i) = loss D j x y := by
  sorry

/- Theorem 6 -/
theorem cone_program_equivalence (D : Sample E V I K) (hw : NonnegativeWeights D)
    (j : K) (x : E) (y : V) :
    (∀ u v, loss D j x y ≤ loss D j u v) ↔
    (∀ u v r z, ConeFeasible D j u v r z → loss D j x y ≤ ∑ i, D.weight i * z i) := by
  sorry

/- Theorem 7 -/
theorem weak_duality (D : Sample E V I K) (j : K)
    (α : I → E) (β : I → V) (γ : I → ℝ)
    (hf : DualFeasible D j α β γ) (x : E) (y : V) :
    dualValue D j α β γ ≤ loss D j x y := by
  sorry

/- Theorem 7 -/
theorem exact_dual_optimum (D : Sample E V I K) (j : K)
    (α : I → E) (β : I → V) (γ : I → ℝ)
    (hf : DualFeasible D j α β γ) (x : E) (y : V)
    (heq : loss D j x y = dualValue D j α β γ) :
    ∀ u v, loss D j x y ≤ loss D j u v := by
  sorry

/- Corollary 8 -/
theorem page_gap (D : Sample E V I K) (hw : NonnegativeWeights D)
    (x₀ : E) (j : K) (x : E) (y : V) :
    spineLoss D x₀ + (atomMass D x₀ -
      pairNorm (tangent D x₀) (min (slope D x₀ j) 0)) * pairNorm (x - x₀) y ≤
      loss D j x y := by
  sorry

/- Corollary 8 -/
theorem strict_certificate_unique (D : Sample E V I K) (hw : NonnegativeWeights D)
    (x₀ : E) (j : K)
    (hc : pairNorm (tangent D x₀) (min (slope D x₀ j) 0) < atomMass D x₀)
    (x : E) (y : V) (heq : loss D j x y = spineLoss D x₀) :
    x = x₀ ∧ y = 0 := by
  sorry

/- Proposition 9 -/
theorem orthant_loss_clipping
    (D : Sample (EuclideanSpace ℝ d) (EuclideanSpace ℝ m) I K)
    (hw : NonnegativeWeights D) (hx : ∀ i, InOrthant (D.spine i))
    (hy : ∀ i, InOrthant (D.normal i)) (j : K)
    (x : EuclideanSpace ℝ d) (y : EuclideanSpace ℝ m) :
    loss D j (positivePart x) (positivePart y) ≤ loss D j x y := by
  sorry

/- Proposition 9 -/
theorem orthant_median_transfer
    (D : Sample (EuclideanSpace ℝ d) (EuclideanSpace ℝ m) I K)
    (hw : NonnegativeWeights D) (hx : ∀ i, InOrthant (D.spine i))
    (hy : ∀ i, InOrthant (D.normal i)) (j : K)
    (x : EuclideanSpace ℝ d) (y : EuclideanSpace ℝ m)
    (hm : IsMedian D j x y) :
    InOrthant (positivePart x) ∧ InOrthant (positivePart y) ∧
      IsMedian D j (positivePart x) (positivePart y) := by
  sorry

/- Proposition 10 -/
theorem restricted_one_page_reduction (D : Sample E V I K) (hw : NonnegativeWeights D)
    (X : Set E) (Y : K → Set V) (x₀ : E) (hx₀ : x₀ ∈ X)
    (hy₀ : ∀ k, (0 : V) ∈ Y k)
    (hg : ‖tangent D x₀‖ ≤ atomMass D x₀) (j : K)
    (hj : ¬pageCertificate D x₀ j) (x : E) (y : V)
    (hmin : ∀ u ∈ X, ∀ v ∈ Y j, loss D j x y ≤ loss D j u v) :
    ∀ k u, u ∈ X → ∀ v, v ∈ Y k → loss D j x y ≤ loss D k u v := by
  sorry

/- Proposition 10 -/
theorem retraction_transfer {T : Type*} (f : T → ℝ) (π : T → T) (s : Set T)
    (hπ : ∀ t, π t ∈ s) (hcontract : ∀ t, f (π t) ≤ f t)
    (m : T) (hmin : ∀ t ∈ s, f m ≤ f t) : ∀ t, f m ≤ f t := by
  sorry

end BookMedianChallenge
