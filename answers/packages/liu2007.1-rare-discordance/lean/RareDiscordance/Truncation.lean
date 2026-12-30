module

public import RareDiscordance.Contamination
public import RareDiscordance.Predictive

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace RareDiscordance


variable {m n : ℕ}

/-- `prop:tail` Excluded prior mass is a binomial tail. -/
theorem prior_tail [Nonempty (Fin m)] (a : Counts m) (ha : ∀ g, 0 < a g)
    (eps : ℚ) (n b : ℕ) :
    ∑ z : Fin n → Option (Fin m),
      (if b < total (countFlags z) then assignmentPrior eps a z else 0) =
      binomialTail n b eps := by
  change _ = ∑ j ∈ Finset.range (n + 1), if b < j then binomialWeight eps n j else 0
  simp only [← count_binomial a ha, countWeight]
  have h (j : ℕ) :
      (if b < j then ∑ z : Fin n → Option (Fin m),
        if total (countFlags z) = j then assignmentPrior eps a z else 0 else 0) =
      ∑ z : Fin n → Option (Fin m), if total (countFlags z) = j then
        (if b < total (countFlags z) then assignmentPrior eps a z else 0) else 0 := by
    by_cases hj : b < j
    · rw [ite_eq_left hj]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : total (countFlags z) = j <;> simp [hz, hj]
    · rw [ite_eq_right hj]
      symm
      exact Finset.sum_eq_zero fun z _ => by
        by_cases hz : total (countFlags z) = j <;> simp [hz, hj]
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range, Nat.lt_succ_of_le (count_bound z)]

lemma per_locus (p : Law m) (eps : ℚ) (l : Likelihood m) (b : ℚ)
    (hp : IsLaw p) (he : 0 ≤ eps ∧ eps ≤ 1)
    (hl : ∀ g, 0 ≤ l g ∧ l g ≤ b) (x : Option (Fin m)) :
    0 ≤ flagFactor p eps l x ∧ flagFactor p eps l x ≤ b * unitFlags eps x := by
  cases x with
  | none =>
    have hnn : 0 ≤ ∑ g, p g * l g := Finset.sum_nonneg fun g _ =>
      mul_nonneg (hp.1 g) (hl g).1
    have hle : ∑ g, p g * l g ≤ ∑ g, p g * b :=
      Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hl g).2 (hp.1 g)
    rw [← Finset.sum_mul, hp.2, one_mul] at hle
    unfold flagFactor cleanFactor unitFlags
    rw [mul_comm b]
    exact ⟨mul_nonneg (sub_nonneg.mpr he.2) hnn,
      mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr he.2)⟩
  | some g =>
    unfold flagFactor unitFlags
    rw [mul_comm b]
    exact ⟨mul_nonneg he.1 (hl g).1, mul_le_mul_of_nonneg_left (hl g).2 he.1⟩

/-- `prop:tail` Scaled prior tail bounds the omitted evidence. -/
theorem binomial_truncation {m : ℕ} (p : Law m) (eps : ℚ)
    (ls : List (Likelihood m)) (a : Counts m) (b : ℕ)
    (bound : Fin ls.length → ℚ) (hp : IsLaw p)
    (he : 0 ≤ eps ∧ eps ≤ 1) (ha : ∀ g, 0 < a g)
    (hbound : ∀ i, 0 ≤ bound i ∧ ∀ g, 0 ≤ ls.get i g ∧ ls.get i g ≤ bound i) :
    0 ≤ boundedEvidence p eps ls a ls.length - boundedEvidence p eps ls a b ∧
    boundedEvidence p eps ls a ls.length - boundedEvidence p eps ls a b ≤
      (∏ i, bound i) * binomialTail ls.length b eps := by
  obtain ⟨g,_⟩ := vector_support (p := p) hp
  let _ : Nonempty (Fin m) := ⟨g⟩
  rw [integrated_count_expansion, integrated_count_expansion, ← Finset.sum_sub_distrib,
    ← prior_tail a ha, Finset.mul_sum]
  constructor
  · refine Finset.sum_nonneg fun z _ => ?_
    rw [ite_eq_left (count_bound z)]
    split
    · exact sub_nonneg.mpr le_rfl
    · rw [sub_zero]
      exact mul_nonneg (Finset.prod_nonneg fun i _ =>
        (per_locus _ _ _ _ hp he (hbound i).2 (z i)).1) (dirichlet_nonneg _ _)
  · refine Finset.sum_le_sum fun z _ => ?_
    rw [ite_eq_left (count_bound z)]
    by_cases hb : b < total (countFlags z)
    · rw [ite_eq_right (not_le.mpr hb), ite_eq_left hb, sub_zero, assignmentPrior,
        ← mul_assoc, ← Finset.prod_mul_distrib]
      exact mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀
        (fun i _ => (per_locus _ _ _ _ hp he (hbound i).2 (z i)).1)
        (fun i _ => (per_locus _ _ _ _ hp he (hbound i).2 (z i)).2))
        (dirichlet_nonneg _ _)
    · rw [ite_eq_left (not_lt.mp hb), ite_eq_right hb, sub_self, mul_zero]

end RareDiscordance
