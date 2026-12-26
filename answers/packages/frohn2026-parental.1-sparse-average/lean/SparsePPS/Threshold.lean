module

public import SparsePPS.Mass

open scoped Classical Topology

@[expose] public noncomputable section

namespace SparsePPS

open Finset

namespace Round

variable {x y : ℚ} {d i : ℕ}

def bit (d i : ℕ) (x : ℚ) : ℚ := if (i : ℚ) < d*x then 1 else 0

def half (d i : ℕ) (x : ℚ) := (bit d i x + (1 - bit d i (1-x))) / 2

lemma bit_mono (d i : ℕ) : Monotone (bit d i) := by
  intro x y h
  have hg := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg d)
  unfold bit
  split_ifs <;> linarith

lemma half_mono (d i : ℕ) : Monotone (half d i) := by
  intro x y h
  unfold half
  linarith [(bit_mono d i) h, (bit_mono d i) (sub_le_sub_left h 1)]

lemma flip (d i : ℕ) (x : ℚ) : half d i (1-x) = 1 - half d i x := by
  unfold half
  rw [sub_sub_cancel]
  ring

lemma bit_zero (d i : ℕ) : bit d i 0 = 0 := by simp [bit]

lemma bit_one (h : i < d) : bit d i 1 = 1 := by simp [bit, h]

lemma half_zero (h : i < d) : half d i 0 = 0 := by simp [half, bit_zero, bit_one h]

lemma half_one (h : i < d) : half d i 1 = 1 := by norm_num [half, bit_zero, bit_one h]

lemma values (d i : ℕ) (x : ℚ) :
    half d i x = 0 ∨ half d i x = 1/2 ∨ half d i x = 1 := by
  unfold half bit
  split_ifs <;> norm_num

def grid (d : ℕ) (x : ℚ) := ∃ n ≤ d, d * x = (n : ℚ)

lemma to_grid (hx : 0 ≤ x) (hx' : x ≤ 1) (hd : x.den ∣ d) : grid d x := by
  obtain ⟨k,rfl⟩ := hd
  have hn := Rat.num_nonneg.mpr hx
  have hi : x.num.natAbs ≤ x.den := by
    have he : (x.num : ℚ) ≤ x.den := by
      rw [← Rat.den_mul_eq_num x]
      simpa using mul_le_mul_of_nonneg_left hx' (Nat.cast_nonneg (α := ℚ) x.den)
    have hc : x.num ≤ (x.den : ℤ) := by exact_mod_cast he
    omega
  refine ⟨x.num.natAbs * k, Nat.mul_le_mul_right _ hi, ?_⟩
  push_cast
  rw [mul_right_comm, Rat.den_mul_eq_num]
  congr 1
  rw [← Int.cast_natCast, Int.natAbs_of_nonneg hn]

lemma grid_flip (h : grid d x) : grid d (1-x) := by
  obtain ⟨n, hn, he⟩ := h
  exact ⟨d-n, Nat.sub_le _ _, by rw [Nat.cast_sub hn]; linarith⟩

lemma sum_bit (h : grid d x) : (∑ i ∈ range d, bit d i x) = d*x := by
  obtain ⟨n, hn, he⟩ := h
  have hf : (range d).filter (fun i : ℕ => (i : ℚ) < n) = range n := by
    ext i
    simp only [mem_filter, mem_range, Nat.cast_lt]
    omega
  simp only [bit, he, ← sum_filter, hf, sum_const, card_range, nsmul_eq_mul, mul_one]

lemma sum_half (h : grid d x) : (∑ i ∈ range d, half d i x) = d*x := by
  unfold half
  rw [← sum_div, sum_add_distrib, sum_sub_distrib, sum_bit h, sum_bit (grid_flip h)]
  simp only [sum_const, card_range, nsmul_eq_mul]
  ring

lemma sum_abs (d : ℕ) (q : ℕ → ℚ → ℚ) (h : ∀ i, Monotone (q i))
    (hx : (∑ i ∈ range d, q i x) = d*x) (hy : (∑ i ∈ range d, q i y) = d*y) :
    (∑ i ∈ range d, |q i x - q i y|) = d*|x-y| := by
  rcases le_total x y with hxy|hxy
  · simp only [abs_of_nonpos (sub_nonpos.mpr (h _ hxy)), abs_of_nonpos (sub_nonpos.mpr hxy),
      sum_neg_distrib, sum_sub_distrib, hx, hy]
    ring
  simp only [abs_of_nonneg (sub_nonneg.mpr (h _ hxy)), abs_of_nonneg (sub_nonneg.mpr hxy),
    sum_sub_distrib, hx, hy]
  ring

lemma sum_pos (hx : grid d x) (hy : grid d y) :
    (∑ i ∈ range d, positive (half d i x - half d i y)) = d*positive (x-y) := by
  rcases le_total x y with hxy|hxy
  · simp only [positive, max_eq_left (sub_nonpos.mpr (half_mono d _ hxy)),
      max_eq_left (sub_nonpos.mpr hxy), sum_const_zero, mul_zero]
  simp only [positive, max_eq_right (sub_nonneg.mpr (half_mono d _ hxy)),
    max_eq_right (sub_nonneg.mpr hxy), sum_sub_distrib, sum_half hx, sum_half hy, mul_sub]

end Round

end SparsePPS
