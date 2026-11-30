import Mathlib
noncomputable section
open scoped BigOperators

-- BEGIN SHARED DEFINITIONS
namespace ClusterCoincidence

variable {α : Type*} [DecidableEq α]

def Valid (F : Finset (Finset α)) : Prop := ∀ C ∈ F, C.Nonempty

def children (F : Finset (Finset α)) (C : Finset α) : Finset (Finset α) :=
  F.filter fun D => D ⊂ C ∧ ¬ ∃ E ∈ F, D ⊂ E ∧ E ⊂ C

def clean (F : Finset (Finset α)) (C : Finset α) : Finset α :=
  C \ (children F C).biUnion id

def arity (F : Finset (Finset α)) (C : Finset α) : ℕ :=
  (children F C).card + (clean F C).card

def indicator (C : Finset α) (x : α) : ℝ := if x ∈ C then 1 else 0

def uniformCoeff (C : Finset α) (x : α) : ℝ := indicator C x / C.card

/-- A single algebraic recurrence equivalent to the three cases in source equation (19).
The attached finset supplies the strict inclusion needed for termination. -/
def esCoeff (F : Finset (Finset α)) (C : Finset α) (x : α) : ℝ :=
  (indicator (clean F C) x +
    ∑ D ∈ (children F C).attach, esCoeff F D.1 x) / arity F C
termination_by C.card
decreasing_by
  exact Finset.card_lt_card (Finset.mem_filter.mp D.property).2.1

/-- Only cardinalities and maximal-child incidence occur in this condition. -/
def LocallyBalanced (F : Finset (Finset α)) (C : Finset α) : Prop :=
  ∀ x, indicator (clean F C) x + ∑ D ∈ children F C, uniformCoeff D x =
    (arity F C : ℝ) * uniformCoeff C x

def Balanced (F : Finset (Finset α)) : Prop :=
  ∀ C ∈ F, LocallyBalanced F C

def CoefficientsEqual (F : Finset (Finset α)) : Prop :=
  ∀ C ∈ F, ∀ x, esCoeff F C x = uniformCoeff C x

def score (F : Finset (Finset α)) (r : Finset α → α → ℝ)
    (w : Finset α → ℝ) (x : α) : ℝ := ∑ C ∈ F, w C * r C x

def FP (F : Finset (Finset α)) (w : Finset α → ℝ) (x : α) : ℝ :=
  score F uniformCoeff w x

def ES (F : Finset (Finset α)) (w : Finset α → ℝ) (x : α) : ℝ :=
  score F (esCoeff F) w x

def PositiveWeights (F : Finset (Finset α)) (w : Finset α → ℝ) : Prop :=
  ∀ C ∈ F, 0 < w C

def SameRanking {β : Type*} (p q : β → ℝ) : Prop :=
  ∀ x y, (p x ≤ p y ↔ q x ≤ q y)

def bump (C : Finset α) : Finset α → ℝ := fun D => 1 + if D = C then 1 else 0

def singletonAdjust [Fintype α] (w : Finset α → ℝ) (a : α → ℝ)
    (C : Finset α) : ℝ := w C + ∑ x : α, if C = {x} then a x else 0

def calibration [Fintype α] (p d : α → ℝ) (x : α) : ℝ :=
  1 + (∑ y : α, |p y + d y / 2|) - p x - d x / 2

def cancellationFamily : Finset (Finset (Fin 4)) :=
  {{0}, {1}, {2}, {3}, {0, 1}, {1, 2}, {2, 3}, {0, 3},
   {0, 1, 2}, {1, 2, 3}, {0, 2, 3}, {0, 1, 3}}

def cancellationRowQ (C : Finset (Fin 4)) (x : Fin 4) : ℚ :=
  if C = {0, 1, 2} then ![1/4, 1/2, 1/4, 0] x else
  if C = {1, 2, 3} then ![0, 1/4, 1/2, 1/4] x else
  if C = {0, 2, 3} then ![1/4, 0, 1/4, 1/2] x else
  if C = {0, 1, 3} then ![1/2, 1/4, 0, 1/4] x else
    (if x ∈ C then 1 else 0) / C.card

def cancellationRow (C : Finset (Fin 4)) (x : Fin 4) : ℝ :=
  cancellationRowQ C x

end ClusterCoincidence
-- END SHARED DEFINITIONS

namespace ClusterCoincidenceChallenge
open ClusterCoincidence
variable {α : Type*} [DecidableEq α]

/-- Section 2: positive denominator. -/
theorem arity_pos {F : Finset (Finset α)} {C : Finset α} (hC : C.Nonempty) :
    0 < arity F C := by
  sorry

/-- Lemma 2.1: uniqueness. -/
theorem esCoeff_unique (F : Finset (Finset α)) (q : Finset α → α → ℝ)
    (hq : ∀ C ∈ F, ∀ x, q C x = (indicator (clean F C) x +
      ∑ D ∈ (children F C).attach, q D.1 x) / arity F C) :
    ∀ C ∈ F, ∀ x, esCoeff F C x = q C x := by
  sorry

/-- Lemma 2.1: support. -/
theorem esCoeff_support (F : Finset (Finset α)) (C : Finset α) (x : α)
    (hx : x ∉ C) : esCoeff F C x = 0 := by
  sorry

/-- Lemma 2.1: source definition. -/
theorem esCoeff_source_cases (F : Finset (Finset α)) (C : Finset α) (x : α) :
    esCoeff F C x = if x ∉ C then 0 else
      if x ∈ clean F C then 1 / arity F C else
        (∑ D ∈ (children F C).attach, esCoeff F D.1 x) / arity F C := by
  sorry

/-- Theorem 2.2. -/
theorem coefficients_iff_balanced {F : Finset (Finset α)} (hF : Valid F) :
    CoefficientsEqual F ↔ Balanced F := by
  sorry

/-- Theorem 2.3. -/
theorem positive_scores_iff_balanced {F : Finset (Finset α)} (hF : Valid F) :
    (∀ w, PositiveWeights F w → ∀ x, ES F w x = FP F w x) ↔ Balanced F := by
  sorry

/-- Corollary 2.4: finite probes. -/
theorem unit_or_bump_witness {F : Finset (Finset α)} (hF : Valid F)
    (hb : ¬ Balanced F) :
    (∃ x, ES F (fun _ => 1) x ≠ FP F (fun _ => 1) x) ∨
    (∃ C ∈ F, ∃ x, ES F (bump C) x ≠ FP F (bump C) x) := by
  sorry

/-- Corollary 2.4: positive witness. -/
theorem positive_score_witness {F : Finset (Finset α)} (hF : Valid F)
    (hb : ¬ Balanced F) :
    ∃ w, PositiveWeights F w ∧ ∃ x, ES F w x ≠ FP F w x := by
  sorry

variable [Fintype α]

/-- Lemma 2.1: FP completeness. -/
theorem uniform_complete {C : Finset α} (hC : C.Nonempty) :
    (∑ x : α, uniformCoeff C x) = 1 := by
  sorry

/-- Lemma 2.1: ES completeness. -/
theorem es_complete {F : Finset (Finset α)} (hF : Valid F) {C : Finset α}
    (hC : C ∈ F) : (∑ x : α, esCoeff F C x) = 1 := by
  sorry

/-- Corollary 3.3 proof: zero-sum discrepancy. -/
theorem discrepancy_sum_zero {F : Finset (Finset α)} (hF : Valid F)
    (w : Finset α → ℝ) : (∑ x : α, (ES F w x - FP F w x)) = 0 := by
  sorry

/-- Lemma 3.1: FP singleton. -/
theorem uniform_singleton (y x : α) :
    uniformCoeff {y} x = if x = y then 1 else 0 := by
  sorry

/-- Lemma 3.1: ES singleton. -/
theorem es_singleton {F : Finset (Finset α)} (hF : Valid F) (y x : α) :
    esCoeff F {y} x = if x = y then 1 else 0 := by
  sorry

/-- Lemma 3.1: calibration. -/
theorem score_singletonAdjust {F : Finset (Finset α)}
    (hs : ∀ x : α, {x} ∈ F) (r : Finset α → α → ℝ)
    (hr : ∀ y x, r {y} x = if x = y then 1 else 0)
    (w : Finset α → ℝ) (a : α → ℝ) (x : α) :
    score F r (singletonAdjust w a) x = score F r w x + a x := by
  sorry

/-- Theorem 3.2: positive additions. -/
theorem calibration_positive (p d : α → ℝ) (x : α) : 0 < calibration p d x := by
  sorry

/-- Corollary 3.3 proof: a discrepancy gap. -/
theorem exists_gap_of_zero_sum [Nonempty α] (d : α → ℝ)
    (hz : (∑ x : α, d x) = 0) (hne : ∃ x, d x ≠ 0) :
    ∃ x y, d y < d x := by
  sorry

/-- Theorem 3.2. -/
theorem calibrated_reversal {F : Finset (Finset α)} (hF : Valid F)
    (hs : ∀ x : α, {x} ∈ F) (w : Finset α → ℝ) (hw : PositiveWeights F w)
    (x y : α) (hg : ES F w y - FP F w y < ES F w x - FP F w x) :
    let v := singletonAdjust w (calibration (FP F w) (fun z => ES F w z - FP F w z))
    PositiveWeights F v ∧ FP F v x < FP F v y ∧ ES F v y < ES F v x := by
  sorry

/-- Corollary 3.3: reversal. -/
theorem positive_ranking_reversal [Nonempty α] {F : Finset (Finset α)}
    (hF : Valid F) (hs : ∀ x : α, {x} ∈ F) (hb : ¬ Balanced F) :
    ∃ w, PositiveWeights F w ∧ ∃ x y, FP F w x < FP F w y ∧ ES F w y < ES F w x := by
  sorry

/-- Corollary 3.3: equivalence. -/
theorem universal_rankings_iff_balanced [Nonempty α] {F : Finset (Finset α)}
    (hF : Valid F) (hs : ∀ x : α, {x} ∈ F) :
    (∀ w, PositiveWeights F w → SameRanking (FP F w) (ES F w)) ↔ Balanced F := by
  sorry

/-- Proposition 4.1: validity. -/
theorem cancellation_valid : Valid cancellationFamily := by
  sorry

/-- Proposition 4.1: singletons. -/
theorem cancellation_singletons (x : Fin 4) : {x} ∈ cancellationFamily := by
  sorry

/-- Proposition 4.1: rational recurrence certificate. -/
theorem cancellation_recurrenceQ : ∀ C ∈ cancellationFamily, ∀ x,
    cancellationRowQ C x = ((if x ∈ clean cancellationFamily C then (1 : ℚ) else 0) +
      ∑ D ∈ (children cancellationFamily C).attach, cancellationRowQ D.1 x) /
        arity cancellationFamily C := by
  sorry

/-- Proposition 4.1: real recurrence certificate. -/
theorem cancellation_recurrence : ∀ C ∈ cancellationFamily, ∀ x,
    cancellationRow C x = (indicator (clean cancellationFamily C) x +
      ∑ D ∈ (children cancellationFamily C).attach, cancellationRow D.1 x) /
        arity cancellationFamily C := by
  sorry

/-- Proposition 4.1: actual coefficients. -/
theorem cancellation_coefficients (C : Finset (Fin 4)) (hC : C ∈ cancellationFamily)
    (x : Fin 4) : esCoeff cancellationFamily C x = cancellationRow C x := by
  sorry

/-- Proposition 4.1: equal scores. -/
theorem cancellation_scores (x : Fin 4) :
    FP cancellationFamily (fun _ => 1) x = 3 ∧
    ES cancellationFamily (fun _ => 1) x = 3 := by
  sorry

/-- Proposition 4.1: local failure. -/
theorem cancellation_not_balanced : ¬ Balanced cancellationFamily := by
  sorry

end ClusterCoincidenceChallenge
