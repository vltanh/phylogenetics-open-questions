module

public import CFNCertificate.Core

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CFNCertificate

local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {n : Nat}

theorem entropyLoss_le_chiSquared (r q : Pattern n → ℝ)
    (data : DataLaw r) (positive : ∀ x ∈ folded n, 0 < q x) :
    entropyLoss r q ≤ chiSquared r q := by
  have total : (∑ x ∈ (folded n).filter fun x => 0 < r x, r x) = 1 := by
    rw [← data.2]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x hx hout
    apply le_antisymm _ (data.1 x hx)
    exact le_of_not_gt (fun h => hout (Finset.mem_filter.mpr ⟨hx, h⟩))
  unfold entropyLoss chiSquared
  rw [← total, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro x hx
  obtain ⟨hx, hr⟩ := Finset.mem_filter.mp hx
  have hq := positive x hx
  calc
    _ ≤ r x * (r x / q x - 1) :=
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hr hq)) hr.le
    _ = _ := by ring

private theorem distance_triangle (p r q : Pattern n → ℝ) :
    diffNorm p q ≤ diffNorm r p + diffNorm r q := by
  unfold diffNorm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  rw [abs_sub_comm (r x) (p x)]
  have h := abs_add_le (p x - r x) (r x - q x)
  rwa [sub_add_sub_cancel] at h

theorem competitor_distance_of_pinsker (r q p : Pattern n → ℝ)
    (data : DataLaw r) (positive : ∀ x ∈ folded n, 0 < q x) (competitive : Competitive r q p)
    (pinskerP : diffNorm r p ^ 2 ≤ 2 * entropyLoss r p)
    (pinskerQ : diffNorm r q ^ 2 ≤ 2 * entropyLoss r q)
    (s : ℝ) (slack : 0 < s ∧ 8 * chiSquared r q < s ^ 2) : diffNorm p q < s := by
  have htri := distance_triangle p r q
  have hchi := entropyLoss_le_chiSquared r q data positive
  have hc := competitive.2
  have hnon (a b : Pattern n → ℝ) : 0 ≤ diffNorm a b :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hsum : (diffNorm r p + diffNorm r q)^2 < s^2 := by
    nlinarith [sq_nonneg (diffNorm r p - diffNorm r q)]
  by_contra! hn
  have hs : 0 ≤ diffNorm r p + diffNorm r q := add_nonneg (hnon r p) (hnon r q)
  nlinarith [mul_nonneg (sub_nonneg.mpr (hn.trans htri)) (add_nonneg hs slack.1.le)]

theorem correlation_le_distance (p q : Pattern n → ℝ) (i j : Fin n) :
    |correlation p i j - correlation q i j| ≤ diffNorm p q := by
  unfold correlation diffNorm
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro x _
  rw [← mul_sub, abs_mul]
  split_ifs <;> simp

theorem correlation_abs_le_one (p : Pattern n → ℝ) (data : DataLaw p) (i j : Fin n) :
    |correlation p i j| ≤ 1 := by
  rw [← data.2]
  unfold correlation
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro x hx
  rw [abs_mul, abs_of_nonneg (data.1 x hx)]
  split_ifs <;> simp

private theorem product_error (a b c d s : ℝ) (hb : |b| ≤ 1) (hc : |c| ≤ 1)
    (ha : |a - c| < s) (hd : |b - d| < s) :
    |a * b - c * d| < 2 * s := by
  calc
    _ = |(a - c) * b + c * (b - d)| := by congr 1; ring
    _ ≤ |(a - c) * b| + |c * (b - d)| := abs_add_le _ _
    _ ≤ |a - c| + |b - d| := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hb)
        (mul_le_of_le_one_left (abs_nonneg _) hc)
    _ < _ := by linarith

theorem quartet_margin_retained (p q : Pattern n → ℝ) (hp : DataLaw p) (hq : DataLaw q)
    (a b c z : Fin n) (s : ℝ) (close : diffNorm p q < s)
    (margin : correlation q a c * correlation q b z + 4 * s <
      correlation q a b * correlation q c z) :
    correlation p a c * correlation p b z < correlation p a b * correlation p c z := by
  have hc (i j : Fin n) := (correlation_le_distance p q i j).trans_lt close
  have hprod (i j u v : Fin n) := product_error
    (correlation p i j) (correlation p u v) (correlation q i j) (correlation q u v) s
    (correlation_abs_le_one p hp u v) (correlation_abs_le_one q hq i j) (hc i j) (hc u v)
  have left := abs_lt.mp (hprod a c b z)
  have right := abs_lt.mp (hprod a b c z)
  linarith [left.2, right.1]

theorem positive_correlation_retained (p q : Pattern n → ℝ) (i j : Fin n) (s G : ℝ)
    (close : diffNorm p q < s) (reference : G ≤ correlation q i j) (slack : s < G / 2) :
    G / 2 < correlation p i j := by
  have h := abs_lt.mp ((correlation_le_distance p q i j).trans_lt close)
  linarith [h.1]

theorem log_path_distance_error (x y G s : ℝ) (hG : 0 < G)
    (hx : G / 2 ≤ x) (hy : G / 2 ≤ y) (close : |x - y| < s) :
    |(-Real.log x) - (-Real.log y)| < 2 * s / G := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm]
    exact this y x hy hx (by rwa [abs_sub_comm]) (le_of_not_ge hxy)
  have hpx : 0 < x := (half_pos hG).trans_le hx
  have hpy : 0 < y := hpx.trans_le hxy
  rw [show -Real.log x - -Real.log y = Real.log y - Real.log x by ring,
    abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hpx hxy)), ← Real.log_div hpy.ne' hpx.ne']
  calc
    _ ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hpy hpx)
    _ = (y - x) / x := by rw [sub_div, div_self hpx.ne']
    _ ≤ (y - x) / (G / 2) := div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) (half_pos hG) hx
    _ < _ := by
      rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub] at close
      calc
        _ < s / (G / 2) := div_lt_div_of_pos_right close (half_pos hG)
        _ = _ := by ring

end CFNCertificate
