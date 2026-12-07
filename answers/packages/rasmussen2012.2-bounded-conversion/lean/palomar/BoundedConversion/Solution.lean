import BoundedConversion.Model

open scoped BigOperators Matrix
open Matrix

namespace BoundedConversionDraft
open BoundedConversion

theorem founder_map_preserves_count {D E : Type*} [Fintype D] [DecidableEq D]
    [Fintype E] [DecidableEq E] (a : D → ℕ) (dest : D → E)
    (cap : D → Option ℕ) (_h : admissible a cap) :
    occupancy (merge dest a) = occupancy a := by
  classical
  unfold occupancy merge
  rw [Finset.sum_comm]
  simp

theorem coalescence_lumping (m : ℕ) (c : ℝ) :
    (∑ _B ∈ (Finset.univ : Finset (Fin m)).powersetCard 2, c) =
      ((m.choose 2 : ℕ) : ℝ) * c := by
  simp [Finset.card_powersetCard, Finset.sum_const]

theorem migration_lumping (m : ℕ) (q : ℝ) :
    (∑ _ : Fin m, q) = (m : ℝ) * q := by
  simp

theorem zero_migration_region_factorization {R X : Type*} [Fintype R] [DecidableEq R]
    [Fintype X] [DecidableEq X] (w : R → X → ℝ) (A : R → Finset X) (x : R → X)
    (_h : ∀ r, 0 < finiteMass (w r) (A r)) :
    (∏ r, finiteCondition (w r) (A r) (x r)) =
      (∏ r, if x r ∈ A r then w r (x r) else 0) /
      (∏ r, finiteMass (w r) (A r)) := by
  simp only [finiteCondition, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl (fun r _ => ?_)
  by_cases hx : x r ∈ A r <;> simp [hx]

theorem conditional_row_sums_to_one {I : Type*} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (g : I → ℝ) (i : I) (_hP : stochastic P)
    (_hg : ∀ j, 0 ≤ g j) (h : 0 < continuation P g i) :
    (∑ j, conditionalStep P g i j) = 1 := by
  simp only [conditionalStep]
  rw [← Finset.sum_div]
  exact div_self h.ne'

private theorem action_bounds {I : Type*} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (hP : stochastic P) (g : I → ℝ)
    (hg : ∀ j, g j ∈ Set.Icc 0 1) (j : ℕ) (i : I) :
    ((P ^ j) *ᵥ g) i ∈ Set.Icc 0 1 := by
  induction j generalizing i with
  | zero => simpa only [pow_zero, Matrix.one_mulVec] using hg i
  | succ j ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      change 0 ≤ (∑ u, P i u * (((P ^ j) *ᵥ g) u)) ∧
        (∑ u, P i u * (((P ^ j) *ᵥ g) u)) ≤ 1
      refine ⟨Finset.sum_nonneg (fun u _ => mul_nonneg (hP.1 i u) (ih u).1), ?_⟩
      rw [← hP.2 i]
      exact Finset.sum_le_sum fun u _ => by
        simpa using mul_le_mul_of_nonneg_left (ih u).2 (hP.1 i u)

private theorem weight_nonneg (z : ℝ) (hz : 0 ≤ z) (n : ℕ) :
    0 ≤ poissonWeight z n := by
  unfold poissonWeight
  positivity

private theorem weight_succ (z : ℝ) (n : ℕ) :
    poissonWeight z (n + 1) = poissonWeight z n * (z / ((n + 1 : ℕ) : ℝ)) := by
  unfold poissonWeight
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

private theorem weight_tail_le (z : ℝ) (hz : 0 ≤ z) (J : ℕ)
    (hJ : z < ((J + 2 : ℕ) : ℝ)) :
    (∑' n : ℕ, poissonWeight z (n + (J + 1))) ≤ scalarTailBound z J := by
  let r := z / ((J + 2 : ℕ) : ℝ)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := by dsimp [r]; exact (div_lt_one (by positivity)).2 hJ
  have hbound (n : ℕ) :
      poissonWeight z (n + (J + 1)) ≤ poissonWeight z (J + 1) * r ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [show n + 1 + (J + 1) = n + (J + 1) + 1 by omega,
          weight_succ, pow_succ, ← mul_assoc]
        have hden : ((J + 2 : ℕ) : ℝ) ≤ ((n + (J + 1) + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show J + 2 ≤ n + (J + 1) + 1 by omega)
        have hratio : z / ((n + (J + 1) + 1 : ℕ) : ℝ) ≤ r :=
          div_le_div_of_nonneg_left hz (by positivity) hden
        exact mul_le_mul ih hratio (by positivity) (by positivity [weight_nonneg z hz (J + 1)])
  have hs : Summable (poissonWeight z) := Real.summable_pow_div_factorial z
  have hleft := (summable_nat_add_iff (J + 1)).2 hs
  have hright := (summable_geometric_of_lt_one hr hr1).mul_left (poissonWeight z (J + 1))
  calc
    (∑' n : ℕ, poissonWeight z (n + (J + 1))) ≤
        ∑' n : ℕ, poissonWeight z (J + 1) * r ^ n :=
      Summable.tsum_le_tsum hbound hleft hright
    _ = scalarTailBound z J := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr hr1]
      rfl

theorem rational_uniformization_enclosure {I : Type*} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (g : I → ℝ) (i : I) (hP : stochastic P)
    (hg : ∀ j, g j ∈ Set.Icc 0 1)
    (z : ℝ) (hz : 0 ≤ z) (J : ℕ) (hJ : z < ((J+2 : ℕ) : ℝ)) :
    truncatedAction P g z J i / (mass z J + scalarTailBound z J) ≤ totalAction P g z i ∧
      totalAction P g z i ≤ (truncatedAction P g z J i + scalarTailBound z J) / mass z J := by
  let f : ℕ → ℝ := fun n => poissonWeight z n * (((P ^ n) *ᵥ g) i)
  have hWeight (n : ℕ) := weight_nonneg z hz n
  have hNonneg (n : ℕ) : 0 ≤ f n :=
    mul_nonneg (hWeight n) (action_bounds P hP g hg n i).1
  have hCompare (n : ℕ) : f n ≤ poissonWeight z n := by
    simpa [f] using mul_le_mul_of_nonneg_left (action_bounds P hP g hg n i).2 (hWeight n)
  have hw : Summable (poissonWeight z) := Real.summable_pow_div_factorial z
  have hf : Summable f := Summable.of_nonneg_of_le hNonneg hCompare hw
  have hexp : (∑' n : ℕ, poissonWeight z n) = Real.exp z := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp z).tsum_eq
  have stepW := hw.sum_add_tsum_nat_add (J + 1)
  have stepF := hf.sum_add_tsum_nat_add (J + 1)
  have hWtail₀ : 0 ≤ ∑' n : ℕ, poissonWeight z (n + (J + 1)) :=
    tsum_nonneg fun n => hWeight _
  have hFtail₀ : 0 ≤ ∑' n : ℕ, f (n + (J + 1)) := tsum_nonneg fun n => hNonneg _
  have hTail : (∑' n : ℕ, poissonWeight z (n + (J + 1))) ≤ scalarTailBound z J :=
    weight_tail_le z hz J hJ
  have hFtail : (∑' n : ℕ, f (n + (J + 1))) ≤ scalarTailBound z J := by
    exact (Summable.tsum_le_tsum (fun n => hCompare (n + (J + 1)))
      ((summable_nat_add_iff (J + 1)).2 hf) ((summable_nat_add_iff (J + 1)).2 hw)).trans hTail
  change mass z J + (∑' n : ℕ, poissonWeight z (n + (J + 1))) = _ at stepW
  rw [hexp] at stepW
  change truncatedAction P g z J i + (∑' n : ℕ, f (n + (J + 1))) = _ at stepF
  have hmass : 0 < mass z J := by
    unfold mass
    have h := Finset.single_le_sum (f := poissonWeight z)
      (fun n _ => hWeight n) (Finset.mem_range.mpr (Nat.zero_lt_succ J))
    have hzero : poissonWeight z 0 = 1 := by simp [poissonWeight]
    rw [hzero] at h
    exact zero_lt_one.trans_le h
  have htruncated : 0 ≤ truncatedAction P g z J i :=
    Finset.sum_nonneg (fun n _ => hNonneg n)
  have hlo : mass z J ≤ Real.exp z := by linarith
  have hhi : Real.exp z ≤ mass z J + scalarTailBound z J := by linarith
  have hactlo : truncatedAction P g z J i ≤ ∑' n : ℕ, f n := by linarith
  have hacthi : (∑' n : ℕ, f n) ≤ truncatedAction P g z J i + scalarTailBound z J := by linarith
  change _ ≤ Real.exp (-z) * (∑' n : ℕ, f n) ∧ _ ≤ _
  unfold totalAction
  rw [Real.exp_neg, ← div_eq_inv_mul]
  refine ⟨(div_le_div_of_nonneg_left htruncated (Real.exp_pos _) hhi).trans
      (div_le_div_of_nonneg_right hactlo (Real.exp_nonneg _)), ?_⟩
  exact (div_le_div_of_nonneg_right hacthi (Real.exp_nonneg _)).trans
    (div_le_div_of_nonneg_left (htruncated.trans hactlo |>.trans hacthi) hmass hlo)

private theorem condition_sum {I : Type*} [Fintype I] [DecidableEq I]
    (w : I → ℝ) (A : Finset I) (hA : 0 < finiteMass w A) :
    ∑ i, finiteCondition w A i = 1 := by
  unfold finiteCondition
  rw [← Finset.sum_filter, ← Finset.sum_div, Finset.filter_univ_mem]
  exact div_self hA.ne'

theorem conditioned_truncation_tv {I : Type*} [Fintype I] [DecidableEq I]
    (w : I → ℝ) (A keep : Finset I) (h : ∀ i, 0 ≤ w i)
    (hA : 0 < finiteMass w A) (hKeep : 0 < finiteMass w (A ∩ keep)) :
    totalVariation (finiteCondition w A) (finiteCondition w (A ∩ keep)) =
      finiteMass w (A \ keep) / finiteMass w A := by
  have hsubset : A ∩ keep ⊆ A := Finset.inter_subset_left
  have hmass : finiteMass w (A ∩ keep) ≤ finiteMass w A :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun i _ _ => h i)
  have hPoint (i : I) :
      |finiteCondition w A i - finiteCondition w (A ∩ keep) i| =
        finiteCondition w (A ∩ keep) i - finiteCondition w A i +
          2 * (if i ∈ A \ keep then w i / finiteMass w A else 0) := by
    by_cases ha : i ∈ A <;> by_cases hk : i ∈ keep
    · have hle := div_le_div_of_nonneg_left (h i) hKeep hmass
      simp [finiteCondition, ha, hk, abs_of_nonpos (sub_nonpos.mpr hle)]
    · have hp := div_nonneg (h i) hA.le
      simp only [finiteCondition, ha, hk, Finset.mem_inter, Finset.mem_sdiff,
        and_false, not_false_eq_true, and_true, ite_true, ite_false, sub_zero,
        abs_of_nonneg hp]
      ring
    · simp [finiteCondition, ha]
    · simp [finiteCondition, ha]
  unfold totalVariation
  simp_rw [hPoint]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    condition_sum w A hA, condition_sum w (A ∩ keep) hKeep, sub_self,
    zero_add, ← Finset.sum_filter, ← Finset.sum_div, Finset.filter_univ_mem]
  change (2 * (finiteMass w (A \ keep) / finiteMass w A)) / 2 = _
  ring

end BoundedConversionDraft
