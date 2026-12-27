import Mathlib

open scoped BigOperators
noncomputable section

namespace EdgeConfidence

abbrev Word (State : Type) (n : ℕ) := Fin n → State

structure FiniteLaw (Outcome : Type) [Fintype Outcome] where
  probability : Outcome → ℝ
  nonnegative : ∀ x, 0 ≤ probability x
  total : ∑ x, probability x = 1

variable {State : Type} [Fintype State] [DecidableEq State]
variable {Edge Param : Type} {n : ℕ}

def setMass (law : FiniteLaw (Word State n)) (event : Set (Word State n)) : ℝ := by
  classical
  exact ∑ x ∈ Finset.univ.filter (fun x => x ∈ event), law.probability x

def «prefix» (t : Fin (n + 1)) (x : Word State n) : Word State t := fun i =>
  x (Fin.castLT i (i.isLt.trans_le (Nat.le_of_lt_succ t.isLt)))

def prefixMass (law : FiniteLaw (Word State n)) (t : Fin (n + 1))
    (observed : Word State t) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x => «prefix» t x = observed), law.probability x

def upperProfile (model : Edge → Param → FiniteLaw (Word State n))
    (upper : Edge → (t : Fin (n + 1)) → Word State t → ℝ) : Prop :=
  ∀ edge theta t x, prefixMass (model edge theta) t x ≤ upper edge t x

def excludedBy (predictor : FiniteLaw (Word State n)) (alpha : ℝ)
    (upper : Edge → (t : Fin (n + 1)) → Word State t → ℝ)
    (edge : Edge) : Set (Word State n) :=
  {x | ∃ t, upper edge t («prefix» t x) < alpha * prefixMass predictor t («prefix» t x)}

theorem fixed_time_coverage (model : Edge → Param → FiniteLaw (Word State n))
    (predictor : FiniteLaw (Word State n)) (alpha : ℝ) (hAlpha : 0 < alpha ∧ alpha < 1)
    (upper : Edge → (t : Fin (n + 1)) → Word State t → ℝ)
    (hUpper : upperProfile model upper) (edge : Edge) (theta : Param) (t : Fin (n + 1)) :
    setMass (model edge theta)
      {x | upper edge t («prefix» t x) < alpha * prefixMass predictor t («prefix» t x)} ≤ alpha := by
  sorry

theorem prefix_coverage (model : Edge → Param → FiniteLaw (Word State n))
    (predictor : FiniteLaw (Word State n)) (alpha : ℝ) (hAlpha : 0 < alpha ∧ alpha < 1)
    (upper : Edge → (t : Fin (n + 1)) → Word State t → ℝ)
    (hUpper : upperProfile model upper) (edge : Edge) (theta : Param) :
    setMass (model edge theta) (excludedBy predictor alpha upper edge) ≤ alpha := by
  sorry

abbrev Base := Fin 4
abbrev ReferenceSide := Base → ℝ

def quarter : ℝ := 1 / 4

def jcTransition (r : ℝ) (source destination : Base) : ℝ :=
  quarter + r * ((if source = destination then 1 else 0) - quarter)

def sideMean (w : ReferenceSide) : ℝ :=
  quarter * ∑ j, w j

def centered (w : ReferenceSide) (j : Base) : ℝ :=
  w j - sideMean w

def edgeNormalizer (d : ℝ) (left right : ReferenceSide) : ℝ :=
  4 * sideMean left * sideMean right + d * (∑ j, centered left j * centered right j)

structure AttachmentCurve where
  constant : ℝ
  linear : ℝ
  reciprocal : ℝ

def AttachmentCurve.value (curve : AttachmentCurve) (a : ℝ) : ℝ :=
  curve.constant + curve.linear * a + curve.reciprocal / a

def AttachmentCurve.slope (curve : AttachmentCurve) (a : ℝ) : ℝ :=
  curve.linear - curve.reciprocal / a ^ 2

def placementCurve (d : ℝ) (left right : ReferenceSide) (query : Base) : AttachmentCurve :=
  let norm := edgeNormalizer d left right
  ⟨(sideMean left * sideMean right + d * centered left query * centered right query) / norm -
    quarter,
    sideMean right * centered left query / norm, d * sideMean left * centered right query / norm⟩

def queryProbability (d a b : ℝ) (left right : ReferenceSide) (query : Base) : ℝ :=
  let msg := fun j => (∑ i, jcTransition a j i * left i) *
    (∑ i, jcTransition (d / a) j i * right i)
  (∑ j, msg j * jcTransition b j query) / (∑ j, msg j)

theorem jc_conditional_likelihood (d a b : ℝ) (left right : ReferenceSide) (query : Base)
    (hd : 0 < d) (ha : a ∈ Set.Icc d 1) (hb : b ∈ Set.Icc 0 1)
    (hLeft : ∀ j, 0 ≤ left j) (hRight : ∀ j, 0 ≤ right j)
    (hNorm : 0 < edgeNormalizer d left right) :
    queryProbability d a b left right query =
      quarter + b * (placementCurve d left right query).value a := by
  sorry

theorem attachment_tangent_bound (curve : AttachmentCurve) (lower upper a : ℝ)
    (hLower : 0 < lower) (hInterval : a ∈ Set.Icc lower upper)
    (hCurvature : curve.reciprocal ≤ 0) (hSlope : 0 ≤ curve.slope lower) :
    curve.value a ≤ curve.value lower + curve.slope lower * (upper - lower) := by
  sorry

def conditionalLikelihood {d : ℕ} (curves : Fin d → AttachmentCurve)
    (weights : Fin d → ℕ) (a b : ℝ) : ℝ :=
  ∏ i, (quarter + b * (curves i).value a) ^ weights i

def pendantEnvelope {d : ℕ} (ceiling : Fin d → ℝ) (weights : Fin d → ℕ) (b : ℝ) : ℝ :=
  ∏ i, (quarter + b * ceiling i) ^ weights i

def boxBound {d : ℕ} (ceiling : Fin d → ℝ) (weights : Fin d → ℕ)
    (bLower bUpper : ℝ) : ℝ :=
  ∏ i, (quarter + (if 0 ≤ ceiling i then bUpper else bLower) * ceiling i) ^ weights i

theorem pendant_log_concave {d : ℕ} (ceiling : Fin d → ℝ) (weights : Fin d → ℕ)
    (hCeiling : ∀ i, -quarter ≤ ceiling i) :
    ConcaveOn ℝ (Set.Ico 0 (1 : ℝ)) (fun b => Real.log (pendantEnvelope ceiling weights b)) := by
  sorry

theorem certified_box_bound {d : ℕ} (curves : Fin d → AttachmentCurve)
    (ceiling : Fin d → ℝ) (weights : Fin d → ℕ) (lower upper bLower bUpper : ℝ)
    (hCeiling : ∀ i a, a ∈ Set.Icc lower upper →
      -quarter ≤ (curves i).value a ∧ (curves i).value a ≤ ceiling i)
    (hLower : 0 ≤ bLower) (hUpper : bUpper ≤ 1)
    (hMaximum : ∃ bStar ∈ Set.Icc bLower bUpper,
      ∀ b ∈ Set.Icc 0 1, pendantEnvelope ceiling weights b ≤ pendantEnvelope ceiling weights bStar) :
    ∀ a ∈ Set.Icc lower upper, ∀ b ∈ Set.Icc 0 1,
      conditionalLikelihood curves weights a b ≤ boxBound ceiling weights bLower bUpper := by
  sorry

end EdgeConfidence
