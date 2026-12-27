module

public import DisplayedAssignment.TripletDefs

open scoped Classical Topology

@[expose] public noncomputable section

namespace DisplayedAssignment

open Finset Filter Matrix

theorem gains (p residual : Bool → ℝ) (ht : p false + p true = 1) :
    guideProbability p residual none =
      (1 - p false * (1 - residual false) - p true * (1 - residual true)) / 3 ∧
    ∀ b, guideProbability p residual (some b) =
      guideProbability p residual none + p b * (1 - residual b) := by
  constructor
  · simp [guideProbability]; linarith
  · intro b
    cases b <;> simp [guideProbability] <;> ring

private lemma bin_total (m : ℕ) (x y : ℝ) :
    ∑ j ∈ range (m + 1), binProbability m x y j = (x + y) ^ m := by
  rw [add_pow]
  exact sum_congr rfl fun _ _ => by unfold binProbability; ring

private lemma bin_nn (m j : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ binProbability m x y j := by
  unfold binProbability
  positivity

private lemma fair_anti (m : ℕ) : Antitone (fairTail m) := by
  intro i j hij
  refine sum_le_sum fun k _ => ?_
  split
  · rename_i hk
    rw [ite_eq_left (hij.trans hk)]
  · split
    · exact bin_nn _ _ _ _ (by norm_num) (by norm_num)
    · exact le_rfl

private lemma bias_anti (m : ℕ) (p q : ℝ) (hp : 0 ≤ p) (hpq : p ≤ q)
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ m) : p ^ j * q ^ (m - j) ≤ p ^ i * q ^ (m - i) := by
  have hq := hp.trans hpq
  calc
    _ = (p ^ i * p ^ (j - i)) * q ^ (m - j) := by rw [← pow_add, Nat.add_sub_of_le hij]
    _ ≤ (p ^ i * q ^ (j - i)) * q ^ (m - j) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hpq _) (pow_nonneg hp _)) (pow_nonneg hq _)
    _ = _ := by rw [mul_assoc, ← pow_add, show j - i + (m - j) = m - i by omega]

theorem fair_control (m : ℕ) (p q α : ℝ) (hp : 0 ≤ p) (hpq : p ≤ q) (ha : α ∈ Set.Icc 0 1) :
    (∑ j ∈ range (m + 1), if fairTail m j ≤ α then binProbability m p q j else 0)
      ≤ α * (p + q) ^ m := by
  let s := (range (m + 1)).filter fun j => fairTail m j ≤ α
  by_cases hs : s.Nonempty
  · let k := s.min' hs
    have hk := mem_filter.mp (min'_mem s hs)
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk.1)
    let v := 2 ^ m * (p ^ k * q ^ (m - k))
    have hv : 0 ≤ v := mul_nonneg (by positivity)
      (mul_nonneg (pow_nonneg hp _) (pow_nonneg (hp.trans hpq) _))
    have hf (j : ℕ) (hj : j ≤ m) : v * binProbability m (1 / 2) (1 / 2) j =
        m.choose j * (p ^ k * q ^ (m - k)) := by
      unfold v binProbability
      have ht : (2 : ℝ) ^ m * ((1 / 2) ^ j * (1 / 2) ^ (m - j)) = 1 := by
        rw [← pow_add, Nat.add_sub_of_le hj, ← mul_pow]
        norm_num
      linear_combination m.choose j * (p ^ k * q ^ (m - k)) * ht
    have ht (j : ℕ) (hj : j ∈ range (m + 1)) :
        (if fairTail m j ≤ α then binProbability m p q j else 0) - α * binProbability m p q j ≤
        v * ((if k ≤ j then binProbability m (1 / 2) (1 / 2) j else 0) -
          α * binProbability m (1 / 2) (1 / 2) j) := by
      have hj' : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
      by_cases he : fairTail m j ≤ α
      · have hkj : k ≤ j := min'_le s j (mem_filter.mpr ⟨hj, he⟩)
        rw [ite_eq_left he, ite_eq_left hkj, ← one_sub_mul, ← one_sub_mul, mul_left_comm, hf j hj']
        apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ha.2)
        unfold binProbability
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (bias_anti m p q hp hpq k j hkj hj') (Nat.cast_nonneg _)
      · have hkj : ¬ k ≤ j := fun h => he ((fair_anti m h).trans hk.2)
        rw [ite_eq_right he, ite_eq_right hkj, mul_sub, mul_zero, mul_left_comm, hf j hj']
        apply sub_le_sub_left
        apply mul_le_mul_of_nonneg_left _ ha.1
        unfold binProbability
        rw [mul_assoc (m.choose j : ℝ) (p ^ j)]
        exact mul_le_mul_of_nonneg_left
          (bias_anti m p q hp hpq j k (le_of_not_ge hkj) hkm) (Nat.cast_nonneg _)
    have hh := sum_le_sum ht
    rw [sum_sub_distrib, ← mul_sum, bin_total, ← mul_sum, sum_sub_distrib, ← mul_sum, bin_total,
      show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num, one_pow, mul_one] at hh
    exact sub_nonpos.mp (hh.trans (mul_nonpos_of_nonneg_of_nonpos hv (sub_nonpos.mpr hk.2)))
  · rw [sum_eq_zero (fun j hj => ite_eq_right fun h => hs ⟨j, mem_filter.mpr ⟨hj, h⟩⟩)]
    exact mul_nonneg ha.1 (pow_nonneg (add_nonneg hp (hp.trans hpq)) _)

theorem triple_size (n : ℕ) (p q r α : ℝ) (hp : 0 ≤ p) (hpq : p ≤ q) (hr : 0 ≤ r)
    (ht : p + q + r = 1) (ha : α ∈ Set.Icc 0 1) :
    tripleTailRisk n p q r α ≤ α := by
  calc
    _ ≤ ∑ m ∈ range (n + 1), α * binProbability n (p + q) r m := by
      refine sum_le_sum fun m _ => ?_
      have h := mul_le_mul_of_nonneg_left (fair_control m p q α hp hpq ha)
        (show 0 ≤ (n.choose m : ℝ) * r ^ (n - m) by positivity)
      rw [mul_sum] at h
      convert h using 1
      · exact sum_congr rfl fun j _ => by rw [mul_ite, mul_zero]
      · unfold binProbability; ring
    _ = α := by rw [← mul_sum, bin_total, ht, one_pow, mul_one]

end DisplayedAssignment
