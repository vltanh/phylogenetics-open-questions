module

/- Adapted from the companion symmetric split toll formalization, PR #616
   (Apache-2.0), preserving the original finite probability model. -/

public import StairsTwo.Bounds
import all StairsTwo.Defs
import all StairsTwo.Clades

public noncomputable section
namespace StairsTwo
open scoped BigOperators

private def yuleClosed (k n : ℕ) : ℝ :=
  if n < k then 0 else if n = k then 1 else 2*(n : ℝ)/((k : ℝ)*(k+1))

private theorem sum_reverse (n : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.Ico 1 n, f (n-i)) = ∑ i ∈ Finset.Ico 1 n, f i := by
  apply Finset.sum_bij (fun i _ => n-i)
  · intro i hi
    have h := Finset.mem_Ico.mp hi
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · intro i hi j hj hij
    have h₁ := Finset.mem_Ico.mp hi
    have h₂ := Finset.mem_Ico.mp hj
    omega
  · intro i hi
    have h := Finset.mem_Ico.mp hi
    exact ⟨n-i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intros
    rfl

private theorem yule_prefix (k : ℕ) (hk : 2 ≤ k) (n : ℕ) (hn : k+1 ≤ n) :
    ∑ i ∈ Finset.Ico 1 n, yuleClosed k i = (n : ℝ) * (n-1 : ℕ) / ((k : ℝ)*(k+1)) := by
  have hkpos : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hkpos' : (k : ℝ)+1 ≠ 0 := by positivity
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)]
    · simp [yuleClosed]
      field_simp
    · intro j hj hjk
      have hj' := Finset.mem_Ico.mp hj
      simp [yuleClosed, show j < k by omega]
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top (by omega), ih]
    have hn' : ¬ n<k := by omega
    have hne : n≠k := by omega
    have hp : (1 : ℕ) ≤ n := by omega
    simp only [yuleClosed, ite_eq_right hn', ite_eq_right hne, Nat.succ_sub_one, Nat.cast_succ,
      Nat.cast_sub hp, Nat.cast_one]
    field_simp
    <;> ring

private theorem yule_prediction (k : ℕ) (hk : 2 ≤ k) (n : ℕ) (hn : 2 ≤ n) :
    yuleClosed k n = (if n=k then (1 : ℝ) else 0) +
      ∑ i ∈ Finset.Ico 1 n, prob .yule n i * (yuleClosed k i + yuleClosed k (n-i)) := by
  by_cases hnk : n ≤ k
  · have hzero : (∑ i ∈ Finset.Ico 1 n,
        prob .yule n i * (yuleClosed k i + yuleClosed k (n-i))) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hi' := Finset.mem_Ico.mp hi
      rw [show yuleClosed k i = 0 by simp [yuleClosed, show i<k by omega],
        show yuleClosed k (n-i) = 0 by simp [yuleClosed, show n-i<k by omega]]
      ring
    rw [hzero]
    by_cases hEq : n=k
    · simp [hEq, yuleClosed]
    · simp [hEq, yuleClosed, show n<k by omega]
  · have hEq : n≠k := by omega
    have hnn : ¬ n<k := by omega
    simp only [ite_eq_right hEq, zero_add]
    unfold prob
    rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_reverse, yule_prefix k hk n (by omega)]
    simp only [yuleClosed, ite_eq_right hEq, ite_eq_right hnn]
    have hnpos : ((n-1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n-1 ≠ 0 by omega)
    have hkpos : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have hkpos' : (k : ℝ)+1 ≠ 0 := by positivity
    field_simp
    <;> ring

theorem yule_expected_closed (n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) :
    expectedClades .yule n k = clades .yule n k := by
  let h : ℕ → ℝ := fun i => if i=k then 1 else 0
  have hh : expectedClades .yule n k = yuleClosed k n := by
    apply recurrence_unique .yule h (fun m => expectedClades .yule m k) (yuleClosed k)
    · simp [expectedClades, average, allTrees, accumulated]
    · simp [yuleClosed, show 1<k by omega]
    · intro m hm
      exact accumulated_recurrence .yule h m hm
    · exact yule_prediction k hk
    · omega
  rw [hh]
  by_cases he : n=k
  · simp [yuleClosed, clades, he]
  · simp [yuleClosed, clades, he, Ne.symm he, Nat.not_lt_of_ge hkn, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]

theorem yule_mean_clades (t : Toll) (n : ℕ) (hn : 1 ≤ n) :
    additiveMean .yule t n = cladeSum .yule n (additiveRootMean .yule t) :=
  mean_clade_formula_of_counts .yule t n hn (fun k hk =>
    yule_expected_closed n k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2)

theorem yule_variance_clades (t : Toll) (n : ℕ) (hn : 1 ≤ n) :
    additiveVariance .yule t n = cladeSum .yule n (additiveRootVariance .yule t) :=
  variance_clade_formula_of_counts .yule t n hn (fun k hk =>
    yule_expected_closed n k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2)

theorem yule_linear_bound (t : Toll) (hs : Symmetric t) (hz : ∀ i, t i i = 0)
    (n : ℕ) (hn : 4 ≤ n) : (n : ℝ)*(t 1 2+t 1 3)^2/45 ≤ additiveVariance .yule t n := by
  apply linear_bound_of_clade_count .yule t hs hz n hn
  rw [yule_expected_closed n 4 (by decide) hn]
  by_cases h : n=4
  · subst n
    norm_num [clades]
  · norm_num [clades, h]
    norm_num [Ne.symm h]
    <;> ring_nf
    <;> exact le_rfl

end StairsTwo
