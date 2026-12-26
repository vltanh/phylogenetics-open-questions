import SegmentLDA.Algebra

namespace SegmentLDA
open scoped BigOperators

/-- An empirical residual cannot exceed the sharp finite-sample variance bound. -/
 theorem residual_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (k : ι) (hsum : ∑ i, r i = 0) :
    (Fintype.card ι : ℝ) * r k ^ 2 ≤
      ((Fintype.card ι : ℝ) - 1) * ∑ i, r i ^ 2 := by
  let e : Finset ι := Finset.univ.erase k
  have hs : (∑ i ∈ e, r i) + r k = 0 := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ k)]
    exact hsum
  have hq : (∑ i ∈ e, r i ^ 2) + r k ^ 2 = ∑ i, r i ^ 2 := by
    exact Finset.sum_erase_add _ _ (Finset.mem_univ k)
  have hc : (e.card : ℝ) + 1 = Fintype.card ι := by
    have hn := Finset.card_erase_add_one (s := Finset.univ) (Finset.mem_univ k)
    exact_mod_cast hn
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq e (fun _ : ι => (1 : ℝ)) r
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  rw [← hc, ← hq]
  rw [show (∑ i ∈ e, r i) = -r k by linarith, neg_sq] at hcs
  nlinarith

 theorem centered_sum {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) :
    ∑ i, (x i - mean x) = 0 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  unfold mean
  field_simp [hn] <;> ring

 theorem witness_scatter_bound {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (x : ι → ℝ) (k : ι) (c : ℝ) (hc : mean x ≤ c) (hk : c ≤ x k) :
    (c - mean x) ^ 2 ≤
      (((Fintype.card ι : ℝ) - 1) / Fintype.card ι) * scatter x := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h := residual_bound (fun i => x i - mean x) k (centered_sum x)
  have hs : (c - mean x) ^ 2 ≤ (x k - mean x) ^ 2 := by nlinarith
  have hb : (Fintype.card ι : ℝ) * (c - mean x) ^ 2 ≤
      ((Fintype.card ι : ℝ) - 1) * scatter x := by
    have hscaled := mul_le_mul_of_nonneg_left hs hn.le
    dsimp [scatter] at *
    nlinarith
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hn).2
  convert hb using 1 <;> ring

/-- Weighted two-term Cauchy--Schwarz, including zero weights. -/
 theorem combine_scatter_bounds (r s u v A B : ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : u ^ 2 ≤ r * A) (hv : v ^ 2 ≤ s * B) :
    (u + v) ^ 2 ≤ (r + s) * (A + B) := by
  rcases eq_or_lt_of_le hr with hr0 | hrp
  · have hu0 : u = 0 := by nlinarith [sq_nonneg u]
    subst u
    nlinarith [mul_nonneg hs hA]
  rcases eq_or_lt_of_le hs with hs0 | hsp
  · have hv0 : v = 0 := by nlinarith [sq_nonneg v]
    subst v
    nlinarith [mul_nonneg hr hB]
  have h1 := mul_le_mul_of_nonneg_left hu (show 0 ≤ s * (r + s) by positivity)
  have h2 := mul_le_mul_of_nonneg_left hv (show 0 ≤ r * (r + s) by positivity)
  have hsq := sq_nonneg (s * u - r * v)
  have hmul : r * s * (u + v) ^ 2 ≤ r * s * ((r + s) * (A + B)) := by
    nlinarith
  exact (mul_le_mul_iff_right₀ (mul_pos hrp hsp)).mp hmul

/-- Actual empirical scores with an overlap witness satisfy the sharp bound.
A real-tree hull intersection supplies such a witness after any projection. -/
 theorem overlap_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    (x : ι → ℝ) (y : κ → ℝ) (i : ι) (j : κ) (c : ℝ)
    (hx : mean x ≤ c) (hy : c ≤ mean y) (hi : c ≤ x i) (hj : y j ≤ c)
    (hD : StrictDomain x y) :
    fisher x y ≤ 2 - 1 / Fintype.card ι - 1 / Fintype.card κ := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hm : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  let r : ℝ := ((Fintype.card ι : ℝ) - 1) / Fintype.card ι
  let s : ℝ := ((Fintype.card κ : ℝ) - 1) / Fintype.card κ
  have hr : 0 ≤ r := by
    have h : (1 : ℝ) ≤ Fintype.card ι := by
      exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card ι))
    exact div_nonneg (sub_nonneg.mpr h) hn.le
  have hs : 0 ≤ s := by
    have h : (1 : ℝ) ≤ Fintype.card κ := by
      exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card κ))
    exact div_nonneg (sub_nonneg.mpr h) hm.le
  have hleft : (c - mean x) ^ 2 ≤ r * scatter x :=
    witness_scatter_bound x i c hx hi
  have hright : (mean y - c) ^ 2 ≤ s * scatter y := by
    have hres := residual_bound (fun k => y k - mean y) j (centered_sum y)
    have hsq : (mean y - c) ^ 2 ≤ (y j - mean y) ^ 2 := by nlinarith
    have hbound : (Fintype.card κ : ℝ) * (mean y - c) ^ 2 ≤
        ((Fintype.card κ : ℝ) - 1) * scatter y := by
      have hscaled := mul_le_mul_of_nonneg_left hsq hm.le
      dsimp [scatter] at *; nlinarith
    dsimp [s]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hm).2
    convert hbound using 1 <;> ring
  have h := combine_scatter_bounds r s (c - mean x) (mean y - c)
    (scatter x) (scatter y) hr hs (scatter_nonneg x) (scatter_nonneg y) hleft hright
  have hconst : r + s = 2 - 1 / Fintype.card ι - 1 / Fintype.card κ := by
    dsimp [r, s]
    field_simp [ne_of_gt hn, ne_of_gt hm]
    ring
  unfold fisher contrast
  apply (div_le_iff₀ hD).2
  rw [← hconst]
  nlinarith

 theorem overlap_bound_lt_two (m n : ℝ) (hm : 0 < m) (hn : 0 < n) :
    2 - 1 / m - 1 / n < 2 := by
  have h1 := one_div_pos.mpr hm
  have h2 := one_div_pos.mpr hn
  linarith

/-- The moments of the sharp repeated-point family yield equality. -/
 theorem sharp_moment_identity (m n : ℝ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hsize : 1 < m ∨ 1 < n) :
    ((1 / m - (2 - 1 / n)) ^ 2) /
      ((1 - 1 / m) + (1 - 1 / n)) = 2 - 1 / m - 1 / n := by
  have hmp : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hnp : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hden : 0 < (1 - 1 / m) + (1 - 1 / n) := by
    have ha : 1 / m ≤ 1 := (div_le_one hmp).2 hm
    have hb : 1 / n ≤ 1 := (div_le_one hnp).2 hn
    rcases hsize with h | h
    · have hlt : 1 / m < 1 := (div_lt_one hmp).2 h; linarith
    · have hlt : 1 / n < 1 := (div_lt_one hnp).2 h; linarith
  apply (div_eq_iff (ne_of_gt hden)).2
  ring

end SegmentLDA
