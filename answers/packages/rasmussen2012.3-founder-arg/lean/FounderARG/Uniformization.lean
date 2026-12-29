module
public import FounderARG.Bridge

public section

open scoped BigOperators

namespace FounderARG

variable {S : Type*} [DecidableEq S] [Fintype S]

private theorem stochastic_one : IsStochastic (1 : Matrix S S ℝ) := by
  constructor
  · intro x y
    rw [Matrix.one_apply]
    split <;> norm_num
  · intro x
    simp [Matrix.one_apply]

omit [DecidableEq S] in
private theorem stochastic_mul {A B : Matrix S S ℝ}
    (hA : IsStochastic A) (hB : IsStochastic B) : IsStochastic (A * B) := by
  refine ⟨fun x z => ?_, fun x => ?_⟩
  · rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun y _ => mul_nonneg (hA.1 x y) (hB.1 y z)
  · simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hB.2, hA.2]

private theorem stochastic_pow {A : Matrix S S ℝ}
    (hA : IsStochastic A) (n : ℕ) : IsStochastic (A ^ n) := by
  induction n with
  | zero => simpa using (stochastic_one : IsStochastic (1 : Matrix S S ℝ))
  | succ n ih => simpa only [pow_succ] using stochastic_mul ih hA

omit [DecidableEq S] [Fintype S] in
private theorem poisson_nonneg (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    0 ≤ poissonWeight a n := by
  unfold poissonWeight
  positivity

omit [DecidableEq S] [Fintype S] in
private theorem poisson_summable (a : ℝ) : Summable (poissonWeight a) := by
  change Summable (fun n : ℕ => Real.exp (-a) * a^n / (n.factorial : ℝ))
  simpa only [mul_div_assoc] using
    (Real.summable_pow_div_factorial a).mul_left (Real.exp (-a))

omit [DecidableEq S] [Fintype S] in
private theorem poisson_sum (a : ℝ) : (∑' n, poissonWeight a n) = 1 := by
  have h : (∑' n : ℕ, a ^ n / (n.factorial : ℝ)) = Real.exp a := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  simp only [poissonWeight, mul_div_assoc, tsum_mul_left, h, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero]

private theorem count_bounds (sl : Slice S) (n : ℕ) (x y : S) :
    0 ≤ countMass sl n x y ∧ countMass sl n x y ≤ poissonWeight sl.mean n := by
  have h := stochastic_mul (stochastic_pow sl.step_stoch n) sl.route_stoch
  have he : ((sl.step ^ n) * sl.route) x y ≤ 1 := by
    rw [← h.2 x]
    exact Finset.single_le_sum (fun u _ => h.1 x u) (Finset.mem_univ y)
  exact ⟨mul_nonneg (poisson_nonneg _ sl.mean_nonneg n) (h.1 x y),
    mul_le_of_le_one_right (poisson_nonneg _ sl.mean_nonneg n) he⟩

private theorem count_summable (sl : Slice S) (x y : S) :
    Summable (fun n => countMass sl n x y) :=
  Summable.of_nonneg_of_le (fun n => (count_bounds sl n x y).1)
    (fun n => (count_bounds sl n x y).2) (poisson_summable sl.mean)

private theorem count_row (sl : Slice S) (n : ℕ) (x : S) :
    (∑ y, countMass sl n x y) = poissonWeight sl.mean n := by
  have h := stochastic_mul (stochastic_pow sl.step_stoch n) sl.route_stoch
  simp [countMass, ← Finset.mul_sum, h.2]

theorem kernel_stochastic (sl : Slice S) : IsStochastic (kernel sl) := by
  refine ⟨fun x y => tsum_nonneg (fun n => (count_bounds sl n x y).1), fun x => ?_⟩
  change (∑ y, ∑' n, countMass sl n x y) = 1
  rw [← Summable.tsum_finsetSum (fun y _ => count_summable sl x y)]
  simp only [count_row, poisson_sum]

private theorem cut_nonneg (sl : Slice S) (m : ℕ) (x y : S) :
    0 ≤ truncated sl m x y := by
  change 0 ≤ ∑ n ∈ Finset.range (m+1), countMass sl n x y
  exact Finset.sum_nonneg fun n _ => (count_bounds sl n x y).1

private theorem cut_le_kernel (sl : Slice S) (m : ℕ) (x y : S) :
    truncated sl m x y ≤ kernel sl x y := by
  change (∑ n ∈ Finset.range (m+1), countMass sl n x y) ≤ ∑' n, countMass sl n x y
  exact (count_summable sl x y).sum_le_tsum _ (fun n _ => (count_bounds sl n x y).1)

private theorem cut_row (sl : Slice S) (m : ℕ) (x : S) :
    (∑ y, truncated sl m x y) = ∑ n ∈ Finset.range (m + 1), poissonWeight sl.mean n := by
  change (∑ y, ∑ n ∈ Finset.range (m + 1), countMass sl n x y) = _
  rw [Finset.sum_comm]
  simp only [count_row]

private theorem row_difference (sl : Slice S) (m : ℕ) (x : S) :
    (∑ y, (kernel sl x y - truncated sl m x y)) = tail sl m := by
  rw [Finset.sum_sub_distrib, (kernel_stochastic sl).2, cut_row, tail]

private theorem cut_row_le_one (sl : Slice S) (m : ℕ) (x : S) :
    (∑ y, truncated sl m x y) ≤ 1 := by
  rw [← (kernel_stochastic sl).2 x]
  exact Finset.sum_le_sum fun y _ => cut_le_kernel sl m x y

private theorem full_cont_bounds (slices : List (Slice S × ℕ)) (z x : S) :
    0 ≤ continuation (slices.map (fun sm => kernel sm.1)) (terminal z) x ∧
      continuation (slices.map (fun sm => kernel sm.1)) (terminal z) x ≤ 1 := by
  induction slices generalizing x with
  | nil => simp only [List.map_nil, continuation, terminal]; split <;> norm_num
  | cons sl slices ih =>
      simp only [List.map_cons, continuation]
      refine ⟨Finset.sum_nonneg (fun y _ => mul_nonneg ((kernel_stochastic sl.1).1 x y) (ih y).1), ?_⟩
      rw [← (kernel_stochastic sl.1).2 x]
      exact Finset.sum_le_sum fun y _ => mul_le_of_le_one_right ((kernel_stochastic sl.1).1 x y) (ih y).2

private theorem continuation_difference (slices : List (Slice S × ℕ)) (z x : S) :
    let h := continuation (slices.map (fun sm => kernel sm.1)) (terminal z) x
    let hCut := continuation (slices.map (fun sm => truncated sm.1 sm.2)) (terminal z) x
    let eps := (slices.map (fun sm => tail sm.1 sm.2)).sum
    0 ≤ h - hCut ∧ h - hCut ≤ eps := by
  induction slices generalizing x with
  | nil => simp [continuation]
  | cons sm slices ih =>
      let F (y : S) := continuation (slices.map (fun sm => kernel sm.1)) (terminal z) y
      let C (y : S) := continuation (slices.map (fun sm => truncated sm.1 sm.2)) (terminal z) y
      let eps := (slices.map (fun sm => tail sm.1 sm.2)).sum
      have hb (y : S) : 0 ≤ F y - C y ∧ F y - C y ≤ eps := ih y
      have he : 0 ≤ eps := (hb x).1.trans (hb x).2
      let A (y : S) := kernel sm.1 x y
      let B (y : S) := truncated sm.1 sm.2 x y
      have eq : (∑ y, A y * F y) - (∑ y, B y * C y) =
          ∑ y, ((A y - B y) * F y + B y * (F y - C y)) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro y _
        ring
      change 0 ≤ (∑ y, A y * F y) - (∑ y, B y * C y) ∧
        (∑ y, A y * F y) - (∑ y, B y * C y) ≤ tail sm.1 sm.2 + eps
      rw [eq]
      refine ⟨Finset.sum_nonneg (fun y _ => ?_), ?_⟩
      · exact add_nonneg
          (mul_nonneg (sub_nonneg.mpr (cut_le_kernel sm.1 sm.2 x y)) (full_cont_bounds slices z y).1)
          (mul_nonneg (cut_nonneg sm.1 sm.2 x y) (hb y).1)
      · calc
          _ ≤ ∑ y, (A y - B y + B y * eps) :=
            Finset.sum_le_sum fun y _ => add_le_add
              (mul_le_of_le_one_right (sub_nonneg.mpr (cut_le_kernel sm.1 sm.2 x y))
                (full_cont_bounds slices z y).2)
              (mul_le_mul_of_nonneg_left (hb y).2 (cut_nonneg sm.1 sm.2 x y))
          _ = tail sm.1 sm.2 + (∑ y, B y) * eps := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, row_difference]
          _ ≤ tail sm.1 sm.2 + eps := by
            exact add_le_add_right (mul_le_of_le_one_left he (cut_row_le_one sm.1 sm.2 x)) _

theorem truncation_bound (slices : List (Slice S × ℕ)) (x z : S) :
    let h := continuation (slices.map (fun sm => kernel sm.1)) (terminal z) x
    let hCut := continuation (slices.map (fun sm => truncated sm.1 sm.2)) (terminal z) x
    let eps := (slices.map (fun sm => tail sm.1 sm.2)).sum
    0 ≤ h - hCut ∧ h - hCut ≤ eps ∧
      (0 < hCut → (h - hCut) / h ≤ min 1 (eps / h)) := by
  dsimp only
  have h := continuation_difference slices z x
  dsimp only at h
  refine ⟨h.1, h.2, fun hc => ?_⟩
  have hp := hc.trans_le (sub_nonneg.mp h.1)
  exact le_min ((div_le_one₀ hp).mpr (sub_le_self _ hc.le))
    (div_le_div_of_nonneg_right h.2 hp.le)

end FounderARG
