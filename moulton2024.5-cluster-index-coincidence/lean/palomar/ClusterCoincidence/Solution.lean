import ClusterCoincidence.Examples
noncomputable section
open scoped BigOperators

namespace ClusterCoincidenceChallenge
open ClusterCoincidence
variable {α : Type*} [DecidableEq α]

/-- Section 2: positive denominator. -/
theorem arity_pos {F : Finset (Finset α)} {C : Finset α} (hC : C.Nonempty) :
    0 < arity F C := by
  exact ClusterCoincidence.arity_pos hC

/-- Lemma 2.1: uniqueness. -/
theorem esCoeff_unique (F : Finset (Finset α)) (q : Finset α → α → ℝ)
    (hq : ∀ C ∈ F, ∀ x, q C x = (indicator (clean F C) x +
      ∑ D ∈ (children F C).attach, q D.1 x) / arity F C) :
    ∀ C ∈ F, ∀ x, esCoeff F C x = q C x := by
  exact ClusterCoincidence.esCoeff_unique F q hq

/-- Lemma 2.1: support. -/
theorem esCoeff_support (F : Finset (Finset α)) (C : Finset α) (x : α)
    (hx : x ∉ C) : esCoeff F C x = 0 := by
  exact ClusterCoincidence.esCoeff_support F C x hx

/-- Lemma 2.1: source definition. -/
theorem esCoeff_source_cases (F : Finset (Finset α)) (C : Finset α) (x : α) :
    esCoeff F C x = if x ∉ C then 0 else
      if x ∈ clean F C then 1 / arity F C else
        (∑ D ∈ (children F C).attach, esCoeff F D.1 x) / arity F C := by
  exact ClusterCoincidence.esCoeff_source_cases F C x

/-- Theorem 2.2. -/
theorem coefficients_iff_balanced {F : Finset (Finset α)} (hF : Valid F) :
    CoefficientsEqual F ↔ Balanced F := by
  exact ClusterCoincidence.coefficients_iff_balanced hF

/-- Theorem 2.3. -/
theorem positive_scores_iff_balanced {F : Finset (Finset α)} (hF : Valid F) :
    (∀ w, PositiveWeights F w → ∀ x, ES F w x = FP F w x) ↔ Balanced F := by
  exact ClusterCoincidence.positive_scores_iff_balanced hF

/-- Corollary 2.4: finite probes. -/
theorem unit_or_bump_witness {F : Finset (Finset α)} (hF : Valid F)
    (hb : ¬ Balanced F) :
    (∃ x, ES F (fun _ => 1) x ≠ FP F (fun _ => 1) x) ∨
    (∃ C ∈ F, ∃ x, ES F (bump C) x ≠ FP F (bump C) x) := by
  exact ClusterCoincidence.unit_or_bump_witness hF hb

/-- Corollary 2.4: positive witness. -/
theorem positive_score_witness {F : Finset (Finset α)} (hF : Valid F)
    (hb : ¬ Balanced F) :
    ∃ w, PositiveWeights F w ∧ ∃ x, ES F w x ≠ FP F w x := by
  exact ClusterCoincidence.positive_score_witness hF hb

variable [Fintype α]

/-- Lemma 2.1: FP completeness. -/
theorem uniform_complete {C : Finset α} (hC : C.Nonempty) :
    (∑ x : α, uniformCoeff C x) = 1 := by
  exact ClusterCoincidence.uniform_complete hC

/-- Lemma 2.1: ES completeness. -/
theorem es_complete {F : Finset (Finset α)} (hF : Valid F) {C : Finset α}
    (hC : C ∈ F) : (∑ x : α, esCoeff F C x) = 1 := by
  exact ClusterCoincidence.es_complete hF hC

/-- Corollary 3.3 proof: zero-sum discrepancy. -/
theorem discrepancy_sum_zero {F : Finset (Finset α)} (hF : Valid F)
    (w : Finset α → ℝ) : (∑ x : α, (ES F w x - FP F w x)) = 0 := by
  exact ClusterCoincidence.discrepancy_sum_zero hF w

/-- Lemma 3.1: FP singleton. -/
theorem uniform_singleton (y x : α) :
    uniformCoeff {y} x = if x = y then 1 else 0 := by
  exact ClusterCoincidence.uniform_singleton y x

/-- Lemma 3.1: ES singleton. -/
theorem es_singleton {F : Finset (Finset α)} (hF : Valid F) (y x : α) :
    esCoeff F {y} x = if x = y then 1 else 0 := by
  exact ClusterCoincidence.es_singleton hF y x

/-- Lemma 3.1: calibration. -/
theorem score_singletonAdjust {F : Finset (Finset α)}
    (hs : ∀ x : α, {x} ∈ F) (r : Finset α → α → ℝ)
    (hr : ∀ y x, r {y} x = if x = y then 1 else 0)
    (w : Finset α → ℝ) (a : α → ℝ) (x : α) :
    score F r (singletonAdjust w a) x = score F r w x + a x := by
  exact ClusterCoincidence.score_singletonAdjust hs r hr w a x

/-- Theorem 3.2: positive additions. -/
theorem calibration_positive (p d : α → ℝ) (x : α) : 0 < calibration p d x := by
  exact ClusterCoincidence.calibration_positive p d x

/-- Corollary 3.3 proof: a discrepancy gap. -/
theorem exists_gap_of_zero_sum [Nonempty α] (d : α → ℝ)
    (hz : (∑ x : α, d x) = 0) (hne : ∃ x, d x ≠ 0) :
    ∃ x y, d y < d x := by
  exact ClusterCoincidence.exists_gap_of_zero_sum d hz hne

/-- Theorem 3.2. -/
theorem calibrated_reversal {F : Finset (Finset α)} (hF : Valid F)
    (hs : ∀ x : α, {x} ∈ F) (w : Finset α → ℝ) (hw : PositiveWeights F w)
    (x y : α) (hg : ES F w y - FP F w y < ES F w x - FP F w x) :
    let v := singletonAdjust w (calibration (FP F w) (fun z => ES F w z - FP F w z))
    PositiveWeights F v ∧ FP F v x < FP F v y ∧ ES F v y < ES F v x := by
  exact ClusterCoincidence.calibrated_reversal hF hs w hw x y hg

/-- Corollary 3.3: reversal. -/
theorem positive_ranking_reversal [Nonempty α] {F : Finset (Finset α)}
    (hF : Valid F) (hs : ∀ x : α, {x} ∈ F) (hb : ¬ Balanced F) :
    ∃ w, PositiveWeights F w ∧ ∃ x y, FP F w x < FP F w y ∧ ES F w y < ES F w x := by
  exact ClusterCoincidence.positive_ranking_reversal hF hs hb

/-- Corollary 3.3: equivalence. -/
theorem universal_rankings_iff_balanced [Nonempty α] {F : Finset (Finset α)}
    (hF : Valid F) (hs : ∀ x : α, {x} ∈ F) :
    (∀ w, PositiveWeights F w → SameRanking (FP F w) (ES F w)) ↔ Balanced F := by
  exact ClusterCoincidence.universal_rankings_iff_balanced hF hs

/-- Proposition 4.1: validity. -/
theorem cancellation_valid : Valid cancellationFamily := by
  exact ClusterCoincidence.cancellation_valid

/-- Proposition 4.1: singletons. -/
theorem cancellation_singletons (x : Fin 4) : {x} ∈ cancellationFamily := by
  exact ClusterCoincidence.cancellation_singletons x

/-- Proposition 4.1: rational recurrence certificate. -/
theorem cancellation_recurrenceQ : ∀ C ∈ cancellationFamily, ∀ x,
    cancellationRowQ C x = ((if x ∈ clean cancellationFamily C then (1 : ℚ) else 0) +
      ∑ D ∈ (children cancellationFamily C).attach, cancellationRowQ D.1 x) /
        arity cancellationFamily C := by
  exact ClusterCoincidence.cancellation_recurrenceQ

/-- Proposition 4.1: real recurrence certificate. -/
theorem cancellation_recurrence : ∀ C ∈ cancellationFamily, ∀ x,
    cancellationRow C x = (indicator (clean cancellationFamily C) x +
      ∑ D ∈ (children cancellationFamily C).attach, cancellationRow D.1 x) /
        arity cancellationFamily C := by
  exact ClusterCoincidence.cancellation_recurrence

/-- Proposition 4.1: actual coefficients. -/
theorem cancellation_coefficients (C : Finset (Fin 4)) (hC : C ∈ cancellationFamily)
    (x : Fin 4) : esCoeff cancellationFamily C x = cancellationRow C x := by
  exact ClusterCoincidence.cancellation_coefficients C hC x

/-- Proposition 4.1: equal scores. -/
theorem cancellation_scores (x : Fin 4) :
    FP cancellationFamily (fun _ => 1) x = 3 ∧
    ES cancellationFamily (fun _ => 1) x = 3 := by
  exact ClusterCoincidence.cancellation_scores x

/-- Proposition 4.1: local failure. -/
theorem cancellation_not_balanced : ¬ Balanced cancellationFamily := by
  exact ClusterCoincidence.cancellation_not_balanced

end ClusterCoincidenceChallenge
