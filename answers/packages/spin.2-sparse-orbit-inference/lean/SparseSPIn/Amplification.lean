import SparseSPIn.Moments

noncomputable section
open scoped BigOperators Classical

namespace SparseSPIn
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem event_mass_nonnegative (q : α → ℝ) (hq0 : ∀ a, 0 ≤ q a)
    (Bad : α → Prop) : 0 ≤ eventMass q Bad := by
  classical
  unfold eventMass
  apply Finset.sum_nonneg
  intro a _
  exact mul_nonneg (hq0 a) (by split_ifs <;> norm_num)

theorem subset_event_probability (q : α → ℝ) (hq : ∑ a, q a = 1)
    (Bad : α → Prop) (B : ℕ) (S : Finset (Fin B)) :
    iidMean q B (fun x => ∏ i ∈ S, if Bad (x i) then (1 : ℝ) else 0) =
      (eventMass q Bad) ^ S.card := by
  classical
  let f : Fin B → α → ℝ := fun i a =>
    if i ∈ S then (if Bad a then 1 else 0) else 1
  have hx (x : Sample α B) :
      (∏ i, f i (x i)) = ∏ i ∈ S, if Bad (x i) then (1 : ℝ) else 0 := by
    simp only [f, Fintype.prod_ite_mem]
  have hs (i : Fin B) : (∑ a, q a * f i a) =
      if i ∈ S then eventMass q Bad else 1 := by
    by_cases hi : i ∈ S <;> simp [f, hi, eventMass, hq]
  have h := tensor_mean q B f
  simp_rw [hx, hs] at h
  simpa only [Fintype.prod_ite_mem, Finset.prod_const] using h

theorem many_bad_union_bound (q : α → ℝ) (hq : ∑ a, q a = 1)
    (hq0 : ∀ a, 0 ≤ q a) (Bad : α → Prop) (B k : ℕ) :
    manyBadRisk q Bad B k ≤ (B.choose k : ℝ) * (eventMass q Bad) ^ k := by
  classical
  let subsets := (Finset.univ : Finset (Fin B)).powersetCard k
  let a : Finset (Fin B) → Sample α B → ℝ :=
    fun S x => ∏ i ∈ S, if Bad (x i) then (1 : ℝ) else 0
  have ha (S : Finset (Fin B)) (x : Sample α B) : 0 ≤ a S x := by
    apply Finset.prod_nonneg
    intro i _
    split_ifs <;> norm_num
  have hpoint (x : Sample α B) :
      (if k ≤ eventCount Bad x then (1 : ℝ) else 0) ≤ ∑ S ∈ subsets, a S x := by
    split_ifs with hx
    · obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hx
      have hmem : S ∈ subsets := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩
      have hall : a S x = 1 := by
        apply Finset.prod_eq_one
        intro i hi
        exact if_pos ((Finset.mem_filter.mp (hS hi)).2)
      calc
        (1 : ℝ) = a S x := hall.symm
        _ ≤ ∑ T ∈ subsets, a T x := Finset.single_le_sum (fun T _ => ha T x) hmem
    · exact Finset.sum_nonneg (fun S _ => ha S x)
  calc
    manyBadRisk q Bad B k ≤ iidMean q B (fun x => ∑ S ∈ subsets, a S x) := by
      unfold manyBadRisk iidMean
      apply Finset.sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_left (hpoint x) (iid_weight_nonnegative q hq0 B x)
    _ = ∑ S ∈ subsets, iidMean q B (a S) := by
      simp only [iidMean, Finset.mul_sum]
      exact Finset.sum_comm
    _ = ∑ S ∈ subsets, (eventMass q Bad) ^ k := by
      apply Finset.sum_congr rfl
      intro S hS
      have hcard := (Finset.mem_powersetCard.mp hS).2
      simpa only [a, hcard] using subset_event_probability q hq Bad B S
    _ = (B.choose k : ℝ) * (eventMass q Bad) ^ k := by
      simp [subsets]

theorem calibrated_majority_failure (p : α → ℝ) (hp : ∑ a, p a = 1)
    (hp0 : ∀ a, 0 ≤ p a) (N : ℕ) (hN : 0 < N)
    (ε : ℝ) (hε : 0 < ε) (hcal : 32 ≤ (N : ℝ) * ε ^ 2) (r : ℕ) :
    manyBadRisk (iidWeight p N) (PairBad p ε) (2 * r + 1) (r + 1) ≤
      ((2 * r + 1).choose (r + 1) : ℝ) * (1 / 16 : ℝ) ^ (r + 1) := by
  classical
  have hmass : eventMass (iidWeight p N) (PairBad p ε) = blockRisk p N ε := rfl
  have h := many_bad_union_bound (iidWeight p N) (iid_weight_total p hp N)
    (iid_weight_nonnegative p hp0 N) (PairBad p ε) (2 * r + 1) (r + 1)
  rw [hmass] at h
  refine le_trans h ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (block_risk_nonnegative p hp0 N ε)
    (calibrated_block_failure p hp hp0 N hN ε hε hcal) _

end SparseSPIn
