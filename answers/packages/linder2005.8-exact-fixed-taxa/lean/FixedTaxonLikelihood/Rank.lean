module
public import FixedTaxonLikelihood.Calculus

@[expose] public noncomputable section

open scoped BigOperators Topology
open FixedTaxonLikelihood Finset MvPolynomial Filter

namespace FixedTaxonLikelihoodProof

/-- `lem:compare` Comparing factored products by a separated interval for the difference of logs. -/
theorem compare_interval {d m e n : ℕ} (p : Factors d m) (c : Counts m)
    (q : Factors e n) (k : Counts n)
    (x : Parameters d) (y : Parameters e)
    (hx : ∀ i, 0 < probability p x i) (hy : ∀ i, 0 < probability q y i)
    (l u gap : ℝ) (width : u-l < gap)
    (interval : logLikelihood p c x - logLikelihood q k y ∈ Set.Icc l u)
    (separation : logLikelihood p c x ≠ logLikelihood q k y →
      gap ≤ |logLikelihood p c x - logLikelihood q k y|) :
    (likelihood p c x < likelihood q k y ↔ u < 0) ∧
    (likelihood p c x = likelihood q k y ↔ l ≤ 0 ∧ 0 ≤ u) ∧
    (likelihood q k y < likelihood p c x ↔ 0 < l) := by
  have hxy : likelihood p c x < likelihood q k y ↔ logLikelihood p c x < logLikelihood q k y := by
    rw [← log_sum p c x hx, ← log_sum q k y hy, Real.log_lt_log_iff
      (likelihood_pos p c x hx) (likelihood_pos q k y hy)]
  have hyx : likelihood q k y < likelihood p c x ↔ logLikelihood q k y < logLikelihood p c x := by
    rw [← log_sum p c x hx, ← log_sum q k y hy, Real.log_lt_log_iff
      (likelihood_pos q k y hy) (likelihood_pos p c x hx)]
  obtain ⟨hl,hu⟩ := interval
  have hlt : likelihood p c x < likelihood q k y ↔ u < 0 := by
    rw [hxy]
    constructor
    · intro h
      have hd := separation h.ne
      rw [abs_of_neg (sub_neg.mpr h)] at hd
      linarith
    · intro h; linarith
  have hgt : likelihood q k y < likelihood p c x ↔ 0 < l := by
    rw [hyx]
    constructor
    · intro h
      have hd := separation h.ne'
      rw [abs_of_pos (sub_pos.mpr h)] at hd
      linarith
    · intro h; linarith
  exact ⟨hlt, by rw [le_antisymm_iff,← not_lt,← not_lt (a := likelihood p c x), hlt, hgt,
    not_lt,not_lt], hgt⟩

end FixedTaxonLikelihoodProof
