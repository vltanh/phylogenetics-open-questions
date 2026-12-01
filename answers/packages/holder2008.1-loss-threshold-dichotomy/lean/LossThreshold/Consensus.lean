import LossThreshold.Defs

namespace LossThreshold
open scoped BigOperators

variable {I B : Type*} [Fintype I] [Fintype B] [DecidableEq B]

theorem expected_branch_loss (P : Posterior I B) (a : ℚ) (S : Finset B) (b : B) :
    (∑ i, P.mass i * branchLoss a S (P.state i) b) =
      (1-a) * marginal P b - if b ∈ S then marginal P b-a else 0 := by
  have hp (i : I) : P.mass i * branchLoss a S (P.state i) b =
      (1-a) * (P.mass i * if b ∈ P.state i then 1 else 0) -
        (if b ∈ S then (P.mass i * if b ∈ P.state i then 1 else 0) -
          a * P.mass i else 0) := by
    by_cases hs : b ∈ S <;> by_cases ht : b ∈ P.state i <;>
      simp [branchLoss, hs, ht] <;> ring
  simp_rw [hp]
  by_cases hs : b ∈ S <;>
    simp [hs, marginal, Finset.sum_sub_distrib, ← Finset.mul_sum, P.total]
  all_goals
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp

/-- Actual posterior expected asymmetric loss equals a constant minus split gain. -/
theorem risk_decomposition (P : Posterior I B) (a : ℚ) (S : Finset B) :
    risk P a S = baseline P a - gain P a S := by
  unfold risk loss
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [expected_branch_loss]
  simp only [Finset.sum_sub_distrib, baseline, gain]

theorem marginal_nonneg (P : Posterior I B) (b : B) : 0 ≤ marginal P b := by
  apply Finset.sum_nonneg
  intro i _
  by_cases h : b ∈ P.state i <;> simp [h, P.nonneg i]

/-- Two incompatible features cannot have posterior probabilities summing above one. -/
theorem incompatible_mass (P : Posterior I B) (R : B → B → Prop)
    (hP : ∀ i, (P.state i : Set B).Pairwise R) (b c : B) (hne : b ≠ c)
    (hbad : ¬R b c) : marginal P b + marginal P c ≤ 1 := by
  have hp (i : I) :
      P.mass i * (if b ∈ P.state i then 1 else 0) +
      P.mass i * (if c ∈ P.state i then 1 else 0) ≤ P.mass i := by
    by_cases hb : b ∈ P.state i <;> by_cases hc : c ∈ P.state i
    · exact False.elim (hbad (hP i hb hc hne))
    · simp [hb, hc]
    · simp [hb, hc]
    · simpa [hb, hc] using P.nonneg i
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hp i)
  simpa only [Finset.sum_add_distrib, marginal, P.total] using hs

/-- The strict threshold convention also covers the tie boundary a=1/2. -/
theorem majority_compatible (P : Posterior I B) (R : B → B → Prop)
    (hP : ∀ i, (P.state i : Set B).Pairwise R) (a : ℚ) (ha : 1/2 ≤ a) :
    (positiveBranches P a : Set B).Pairwise R := by
  intro b hb c hc hne
  have hb' : a < marginal P b := (Finset.mem_filter.mp hb).2
  have hc' : a < marginal P c := (Finset.mem_filter.mp hc).2
  by_contra hbad
  have h := incompatible_mass P R hP b c hne hbad
  linarith

theorem gain_le_positive (P : Posterior I B) (a : ℚ) (S : Finset B) :
    gain P a S ≤ gain P a (positiveBranches P a) := by
  unfold gain
  apply Finset.sum_le_sum
  intro b _
  by_cases hs : b ∈ S <;> by_cases hp : a < marginal P b <;>
    simp [hs, positiveBranches, hp] <;> linarith

/-- At and above one-half, a feasible minimum-risk report is obtained by thresholding. -/
theorem majority_minimizes (P : Posterior I B) (R : B → B → Prop)
    (hP : ∀ i, (P.state i : Set B).Pairwise R) (a : ℚ) (ha : 1/2 ≤ a) :
    (positiveBranches P a : Set B).Pairwise R ∧
      ∀ S : Finset B, risk P a (positiveBranches P a) ≤ risk P a S := by
  refine ⟨majority_compatible P R hP a ha, ?_⟩
  intro S
  rw [risk_decomposition, risk_decomposition]
  exact sub_le_sub_left (gain_le_positive P a S) _

/-- Discarding features with zero marginal never increases risk when a≥0. -/
theorem discard_unobserved (P : Posterior I B) (a : ℚ) (ha : 0 ≤ a)
    (C S : Finset B) (hzero : ∀ b, b ∉ C → marginal P b = 0) :
    risk P a (S ∩ C) ≤ risk P a S := by
  rw [risk_decomposition, risk_decomposition]
  apply sub_le_sub_left
  unfold gain
  apply Finset.sum_le_sum
  intro b _
  by_cases hs : b ∈ S <;> by_cases hc : b ∈ C
  · simp [hs, hc]
  · simp [hs, hc, hzero b hc, ha]
  · simp [hs, hc]
  · simp [hs, hc]

end LossThreshold
