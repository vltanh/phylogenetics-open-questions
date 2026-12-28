import MarkovGeoPIP.Defs

namespace MarkovGeoPIP

open scoped BigOperators

theorem apply_add {ι : Type*} [Fintype ι] (K : Kernel ι) (v w : ι → ℝ) :
    applyKernel K (v + w) = applyKernel K v + applyKernel K w := by
  funext i
  simp [applyKernel, mul_add, Finset.sum_add_distrib]

theorem apply_sub {ι : Type*} [Fintype ι] (K : Kernel ι) (v w : ι → ℝ) :
    applyKernel K (v - w) = applyKernel K v - applyKernel K w := by
  funext i
  simp [applyKernel, mul_sub, Finset.sum_sub_distrib]

theorem apply_abs_bound {ι : Type*} [Fintype ι] (K : Kernel ι) (q D : ℝ)
    (hK : IsSubstochastic K q) (hD : 0 ≤ D) (v : ι → ℝ)
    (hv : ∀ i, |v i| ≤ D) (i : ι) : |applyKernel K v i| ≤ q * D := by
  calc
    |applyKernel K v i| ≤ ∑ j, |K i j * v j| := by
      exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, K i j * |v j| := by
      apply Finset.sum_congr rfl
      intro j _
      rw [abs_mul, abs_of_nonneg (hK.1 i j)]
    _ ≤ ∑ j, K i j * D := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hv j) (hK.1 i j)
    _ = (∑ j, K i j) * D := by rw [Finset.sum_mul]
    _ ≤ q * D := mul_le_mul_of_nonneg_right (hK.2 i) hD

theorem iterate_abs_bound {ι : Type*} [Fintype ι] (K : Kernel ι) (q D : ℝ)
    (hK : IsSubstochastic K q) (hq : 0 ≤ q) (hD : 0 ≤ D)
    (v : ι → ℝ) (hv : ∀ i, |v i| ≤ D) (r : ℕ) (i : ι) :
    |iterateKernel K v r i| ≤ q ^ r * D := by
  induction r generalizing i with
  | zero => simpa [iterateKernel] using hv i
  | succ r ih =>
      have h := apply_abs_bound K q (q ^ r * D) hK
        (mul_nonneg (pow_nonneg hq _) hD) (iterateKernel K v r) ih i
      simpa [iterateKernel, pow_succ, mul_assoc, mul_left_comm, mul_comm] using h

theorem iterate_summable {ι : Type*} [Fintype ι] (K : Kernel ι) (q : ℝ)
    (hK : IsSubstochastic K q) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (v : ι → ℝ) (i : ι) : Summable (fun r => iterateKernel K v r i) := by
  let D := ∑ j, |v j|
  have hD : 0 ≤ D := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hv : ∀ j, |v j| ≤ D := fun j =>
    Finset.single_le_sum (fun k _ => abs_nonneg (v k)) (Finset.mem_univ j)
  apply ((summable_geometric_of_lt_one hq0 hq1).mul_right D).of_norm_bounded
  intro r
  simpa only [Real.norm_eq_abs] using iterate_abs_bound K q D hK hq0 hD v hv r i

theorem close_equation {ι : Type*} [Fintype ι] (K : Kernel ι) (q : ℝ)
    (hK : IsSubstochastic K q) (hq0 : 0 ≤ q) (hq1 : q < 1) (v : ι → ℝ) :
    close K v = v + applyKernel K (close K v) := by
  funext i
  have hs := iterate_summable K q hK hq0 hq1 v i
  have htail : HasSum (fun r => applyKernel K (iterateKernel K v r) i)
      (applyKernel K (close K v) i) := by
    simpa [applyKernel, close] using
      (hasSum_sum (s := Finset.univ) (fun j _ =>
        (iterate_summable K q hK hq0 hq1 v j).hasSum.mul_left (K i j)))
  calc
    close K v i = iterateKernel K v 0 i + ∑' r, iterateKernel K v (r + 1) i :=
      hs.tsum_eq_zero_add
    _ = v i + applyKernel K (close K v) i := by
      simp only [iterateKernel]
      rw [htail.tsum_eq]

theorem fixed_point_unique {ι : Type*} [Fintype ι] (K : Kernel ι) (q : ℝ)
    (hK : IsSubstochastic K q) (hq1 : q < 1) (v f g : ι → ℝ)
    (hf : f = v + applyKernel K f) (hg : g = v + applyKernel K g) : f = g := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl hi =>
      letI := hi
      exact funext fun i => isEmptyElim i
  | inr hi =>
      letI := hi
      let d := f - g
      have hd : d = applyKernel K d := by
        rw [apply_sub]
        funext i
        have hfi := congrFun hf i
        have hgi := congrFun hg i
        dsimp [d] at *
        linarith
      obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ
        (fun i => |d i|) Finset.univ_nonempty
      have hb := apply_abs_bound K q |d j| hK (abs_nonneg _) d
        (fun i => hj i (Finset.mem_univ i)) j
      rw [← congrFun hd j] at hb
      have hz : |d j| = 0 := by nlinarith [abs_nonneg (d j)]
      funext i
      have hzi : |d i| = 0 := le_antisymm (by simpa [hz] using hj i (Finset.mem_univ i))
        (abs_nonneg _)
      exact sub_eq_zero.mp (abs_eq_zero.mp hzi)

theorem close_unique {ι : Type*} [Fintype ι] (K : Kernel ι) (q : ℝ)
    (hK : IsSubstochastic K q) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (v f : ι → ℝ) (hf : f = v + applyKernel K f) : f = close K v :=
  fixed_point_unique K q hK hq1 v f (close K v) hf
    (close_equation K q hK hq0 hq1 v)

theorem iterate_word_sum {ι : Type*} [Fintype ι] (K : Kernel ι) (v : ι → ℝ)
    (r : ℕ) (i : ι) : iterateKernel K v r i = ∑ w : Words ι r, wordValue K v r i w := by
  induction r generalizing i with
  | zero =>
      change v i = ∑ _ : PUnit, v i
      simp
  | succ r ih =>
      change applyKernel K (iterateKernel K v r) i =
        ∑ w : ι × Words ι r, K i w.1 * wordValue K v r w.1 w.2
      simp only [applyKernel, ih, Fintype.sum_prod_type, Finset.mul_sum]

theorem word_list_value {ι : Type*} (K : Kernel ι) (v : ι → ℝ)
    (r : ℕ) (i : ι) (w : Words ι r) :
    wordValue K v r i w = listValue K v i (wordList r w) := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih => simp [wordValue, wordList, listValue, ih]

theorem wordList_length {ι : Type*} (r : ℕ) (w : Words ι r) : (wordList r w).length = r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [wordList, ih]

theorem wordList_injective {ι : Type*} (r : ℕ) : Function.Injective (wordList (ι := ι) r) := by
  induction r with
  | zero =>
      intro x y _
      exact @Subsingleton.elim PUnit _ x y
  | succ r ih =>
      intro x y h
      have h' := List.cons.inj h
      exact Prod.ext h'.1 (ih h'.2)

theorem wordList_surjective {ι : Type*} (xs : List ι) :
    ∃ w : Words ι xs.length, wordList xs.length w = xs := by
  induction xs with
  | nil => exact ⟨PUnit.unit, rfl⟩
  | cons x xs ih =>
      obtain ⟨w, hw⟩ := ih
      exact ⟨(x, w), by simp [wordList, hw]⟩

theorem resolvent_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Kernel ι) (q : ℝ) (hK : IsSubstochastic K q)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (v : ι → ℝ) :
    applyKernel (resolvent K) v = close K v := by
  apply close_unique K q hK hq0 hq1 v
  funext i
  have heq : ∀ j, resolvent K i j =
      (if i = j then 1 else 0) + ∑ a, K i a * resolvent K a j := by
    intro j
    exact congrFun (close_equation K q hK hq0 hq1 (fun a => if a = j then 1 else 0)) i
  change (∑ j, resolvent K i j * v j) =
    v i + ∑ a, K i a * ∑ j, resolvent K a j * v j
  calc
    ∑ j, resolvent K i j * v j =
        ∑ j, ((if i = j then 1 else 0) + ∑ a, K i a * resolvent K a j) * v j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [heq j]
    _ = v i + ∑ a, K i a * ∑ j, resolvent K a j * v j := by
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      congr 1
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm

theorem resolvent_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Kernel ι) (q : ℝ) (hK : IsSubstochastic K q)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (i j : ι) :
    resolvent K i j - ∑ a, K i a * resolvent K a j = (if i = j then 1 else 0) := by
  have h := congrFun (close_equation K q hK hq0 hq1
    (fun a => if a = j then 1 else 0)) i
  change resolvent K i j = (if i = j then 1 else 0) +
    ∑ a, K i a * resolvent K a j at h
  linarith

end MarkovGeoPIP
