import MarkovGeoPIP.Histories

namespace MarkovGeoPIP

open scoped BigOperators

theorem countMoment_summable {ι : Type*} [Fintype ι] (K : Kernel ι) (q : ℝ)
    (hK : IsSubstochastic K q) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (v : ι → ℝ) (i : ι) :
    Summable (fun r : ℕ => ((r + 1 : ℕ) : ℝ) * iterateKernel K v r i) := by
  let D := ∑ j, |v j|
  have hD : 0 ≤ D := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hv : ∀ j, |v j| ≤ D := fun j =>
    Finset.single_le_sum (fun k _ => abs_nonneg (v k)) (Finset.mem_univ j)
  have hqnorm : ‖q‖ < 1 := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hq0] using hq1
  have hfirst : Summable (fun r : ℕ => (r : ℝ) * q ^ r) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hqnorm).summable
  have hgeom := summable_geometric_of_lt_one hq0 hq1
  have hbound : Summable (fun r : ℕ => ((r + 1 : ℕ) : ℝ) * q ^ r * D) := by
    simpa [Nat.cast_add, Nat.cast_one, add_mul] using (hfirst.add hgeom).mul_right D
  apply hbound.of_norm_bounded
  intro r
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (iterate_abs_bound K q D hK hq0 hD v hv r i)
    (Nat.cast_nonneg _)).trans_eq (by ring)

theorem countMoment_equation {ι : Type*} [Fintype ι] (K : Kernel ι) (q : ℝ)
    (hK : IsSubstochastic K q) (hq0 : 0 ≤ q) (hq1 : q < 1) (v : ι → ℝ) :
    countMoment K v = close K v + applyKernel K (countMoment K v) := by
  funext i
  have hs := iterate_summable K q hK hq0 hq1 v i
  have hm := countMoment_summable K q hK hq0 hq1 v i
  have hshift : Summable (fun r : ℕ => iterateKernel K v (r + 1) i) :=
    hs.comp_injective (i := fun r : ℕ => r + 1) (fun _ _ h => Nat.add_right_cancel h)
  have happly : HasSum
      (fun r : ℕ => ((r + 1 : ℕ) : ℝ) * iterateKernel K v (r + 1) i)
      (applyKernel K (countMoment K v) i) := by
    have h := hasSum_sum (s := Finset.univ) (fun j _ =>
      (countMoment_summable K q hK hq0 hq1 v j).hasSum.mul_left (K i j))
    simpa [iterateKernel, applyKernel, countMoment, Finset.mul_sum,
      mul_assoc, mul_left_comm, mul_comm] using h
  have htail : HasSum
      (fun r : ℕ => ((r + 2 : ℕ) : ℝ) * iterateKernel K v (r + 1) i)
      (applyKernel K (countMoment K v) i + ∑' r : ℕ, iterateKernel K v (r + 1) i) := by
    convert happly.add hshift.hasSum using 1 <;> ext r <;> push_cast <;> ring
  have hzero := hs.tsum_eq_zero_add
  calc
    countMoment K v i = v i + ∑' r : ℕ,
        ((r + 2 : ℕ) : ℝ) * iterateKernel K v (r + 1) i := by
      simpa [countMoment, iterateKernel, Nat.add_assoc] using hm.tsum_eq_zero_add
    _ = v i + (applyKernel K (countMoment K v) i +
        ∑' r : ℕ, iterateKernel K v (r + 1) i) := by rw [htail.tsum_eq]
    _ = close K v i + applyKernel K (countMoment K v) i := by
      change close K v i = v i + ∑' r : ℕ, iterateKernel K v (r + 1) i at hzero
      linarith

theorem countMoment_solve {ι : Type*} [Fintype ι] (K : Kernel ι) (q : ℝ)
    (hK : IsSubstochastic K q) (hq0 : 0 ≤ q) (hq1 : q < 1) (v : ι → ℝ) :
    countMoment K v = close K (close K v) :=
  close_unique K q hK hq0 hq1 (close K v) (countMoment K v)
    (countMoment_equation K q hK hq0 hq1 v)

theorem Model.count_is_history_sum {C : Type*} [Fintype C] {n : ℕ}
    (M : Model C n) (x : State C n) :
    M.countSuffix x = ∑' r : ℕ, ((r + 1 : ℕ) : ℝ) *
      ∑ w : Words (State C n) r, wordValue M.kernel M.terminal r x w := by
  exact tsum_congr (fun r => congrArg (fun v : ℝ => ((r + 1 : ℕ) : ℝ) * v)
    (iterate_word_sum M.kernel M.terminal r x))

theorem Model.count_recurrence {C : Type*} [Fintype C] {n : ℕ}
    (M : Model C n) (i : Position n) :
    (fun a => M.countSuffix (i, a)) = close M.emptyKernel (fun a =>
      M.suffix (i, a) + ∑ j : Position n, if i < j then
        M.q * M.block a i j * applyKernel M.transition (fun b => M.countSuffix (j, b)) a
      else 0) := by
  apply close_unique M.emptyKernel M.q M.emptyKernel_contracts M.q_nonneg M.q_lt_one
  funext a
  have h := congrFun (countMoment_equation M.kernel M.q M.kernel_contracts
    M.q_nonneg M.q_lt_one M.terminal) (i, a)
  change M.countSuffix (i, a) = M.suffix (i, a) + applyKernel M.kernel M.countSuffix (i, a) at h
  rw [M.kernel_split] at h
  simpa [add_assoc, add_comm, add_left_comm] using h

theorem Model.posterior_mean_path_formula {C : Type*} [Fintype C] {n : ℕ}
    (M : Model C n) (alpha : C → ℝ) :
    M.posteriorMean alpha =
      (∑ a, alpha a * (∑' r : ℕ, ((r + 1 : ℕ) : ℝ) *
        ∑ w : Words (State C n) r, wordValue M.kernel M.terminal r (0, a) w)) /
      (∑ a, alpha a * (∑' r : ℕ,
        ∑ w : Words (State C n) r, wordValue M.kernel M.terminal r (0, a) w)) := by
  unfold Model.posteriorMean Model.countNumerator Model.likelihood
  refine congrArg₂ (· / ·) ?_ ?_
  · exact Finset.sum_congr rfl (fun a _ =>
      congrArg (alpha a * ·) (M.count_is_history_sum (0, a)))
  · exact Finset.sum_congr rfl (fun a _ =>
      congrArg (alpha a * ·) (M.suffix_is_history_sum (0, a)))

end MarkovGeoPIP
