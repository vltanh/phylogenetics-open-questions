module

public import ClusterCuts.Degree
import all ClusterCuts.Degree

public noncomputable section

namespace ClusterCuts

open Finset Filter Real
open scoped Topology

private lemma tail_as_sum {n k : ℕ} (hk : k ≤ n) (p : ℝ) :
    binTail n p k = ∑ i ∈ range (k+1), binMass n p i := by
  unfold binTail
  apply sum_congr _ (fun _ _ => rfl)
  ext i
  simp only [mem_filter, mem_range, Nat.cast_le]
  omega

/-- Summing the adjacent-mass relation gives an exact correction to
the geometric estimate for the last mass. -/
theorem bin_tail_identity (n k : ℕ) (p : ℝ) (hk : k ≤ n) :
    ((n : ℝ) * p - k) * binTail n p k + ∑ i ∈ range k, binTail n p i =
      ((n : ℝ) - k) * p * binMass n p k := by
  induction k with
  | zero =>
    rw [tail_as_sum hk]
    simp
  | succ k ih =>
    have h := degree_ratio_identity n k hk p
    have hsum : binTail n p (k+1 : ℕ) = binTail n p k + binMass n p (k+1) := by
      rw [tail_as_sum hk, tail_as_sum (Nat.le_of_succ_le hk), sum_range_succ]
    rw [hsum, sum_range_succ, Nat.cast_add, Nat.cast_one]
    linear_combination ih (Nat.le_of_succ_le hk) + h

private lemma tail_error_le {n k : ℕ} {p r : ℝ} (hk : k < n) (hp : 0 < p) (hp1 : p < 1)
    (hr : 0 < r) (hr1 : r < 1) (ratio : (k : ℝ) ≤ r * (((n : ℝ) - k) * p)) :
    (∑ i ∈ range k, binTail n p i) ≤ (1 / (1-r)) * binTail n p k := by
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (sub_pos.mpr hr1), mul_comm, mul_sum,
    tail_as_sum hk.le, sum_range_succ]
  refine le_trans (sum_le_sum ?_) (le_add_of_nonneg_right (degree_mass_pos hk.le hp hp1).le)
  intro i hi
  have hik := (mem_range.mp hi).le
  have hin := hik.trans_lt hk
  rw [tail_as_sum hin.le]
  refine degree_geometric hp hp1 hr hin ((Nat.cast_le.mpr hik).trans (ratio.trans ?_))
  gcongr

theorem bin_tail_ratio_bounds (n k : ℕ) (p r : ℝ)
    (hk : k < n) (hp : 0 < p) (hp1 : p < 1) (hr : 0 < r) (hr1 : r < 1)
    (ratio : (k : ℝ) ≤ r * (((n : ℝ) - k) * p)) (hgap : 0 < (n : ℝ) * p - k) :
    (((n : ℝ) - k) * p) / (n * p - k + 1 / (1-r)) ≤ binTail n p k / binMass n p k ∧
    binTail n p k / binMass n p k ≤ (((n : ℝ) - k) * p) / (n * p - k) := by
  have hM := degree_mass_pos hk.le hp hp1
  have htail := bin_tail_identity n k p hk.le
  have h0 : 0 ≤ ∑ i ∈ range k, binTail n p i :=
    sum_nonneg (fun _ _ => degree_tail_nonneg n hp hp1 _)
  have h1 := tail_error_le hk hp hp1 hr hr1 ratio
  have hd : 0 < (n : ℝ) * p - k + 1 / (1-r) :=
    add_pos hgap (one_div_pos.mpr (sub_pos.mpr hr1))
  constructor
  · rw [div_le_div_iff₀ hd hM, ← htail, mul_add]
    linarith
  · rw [div_le_div_iff₀ hM hgap, ← htail]
    linarith

/-- The final mass accounts for a limiting fraction of the lower tail.
The trial count may differ from the population size by a sublinear term. -/
theorem bin_tail_ratio_of_size (a c : ℝ) (hc : 0 < c) (hca : c < a)
    (n k : ℕ → ℕ) (hn : Tendsto (fun m : ℕ => (n m : ℝ) / m) atTop (𝓝 1))
    (hk : Tendsto (fun m : ℕ => (k m : ℝ) / log m) atTop (𝓝 c)) :
    Tendsto (fun m : ℕ => binTail (n m) (a * log m / m) (k m) /
      binMass (n m) (a * log m / m) (k m)) atTop (𝓝 (a / (a-c))) := by
  have ha := hc.trans hca
  let p := fun m : ℕ => a * log m / m
  have hp : Tendsto p atTop (𝓝 0) := by
    have ht : Tendsto (fun m : ℕ => log m / (m : ℝ)) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    simpa only [p, mul_div_assoc, mul_zero] using ht.const_mul a
  have log_top : Tendsto (fun m : ℕ => log m) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have log_pos := log_top.eventually (eventually_gt_atTop 0)
  have hnp : Tendsto (fun m : ℕ => n m * p m / log m) atTop (𝓝 a) := by
    have ht := hn.mul_const a
    rw [one_mul] at ht
    apply ht.congr'
    filter_upwards [log_pos, eventually_gt_atTop 0] with m hl hm
    unfold p
    field_simp
  have num : Tendsto (fun m : ℕ => ((n m : ℝ) - k m) * p m / log m) atTop (𝓝 a) := by
    have ht := hnp.sub (hk.mul hp)
    rw [mul_zero, sub_zero] at ht
    apply ht.congr'
    filter_upwards with m
    ring
  have den : Tendsto (fun m : ℕ => (n m * p m - k m) / log m) atTop (𝓝 (a-c)) := by
    simpa only [sub_div] using hnp.sub hk
  obtain ⟨r,hr,hr1⟩ := exists_between ((div_lt_one ha).mpr hca)
  have hr0 := (div_pos hc ha).trans hr
  have hcr : c < r * a := (div_lt_iff₀ ha).mp hr
  have den' : Tendsto (fun m : ℕ => (n m * p m - k m + 1 / (1-r)) / log m)
      atTop (𝓝 (a-c)) := by
    simpa only [add_div, add_zero] using
      den.add (tendsto_const_nhds.div_atTop log_top (a := 1 / (1-r)))
  have hgap := sub_pos.mpr hca
  have bounds : ∀ᶠ m : ℕ in atTop,
      let t := binTail (n m) (p m) (k m) / binMass (n m) (p m) (k m)
      let u := ((n m : ℝ) - k m) * p m / log m
      u / ((n m * p m - k m + 1 / (1-r)) / log m) ≤ t ∧
      t ≤ u / ((n m * p m - k m) / log m) := by
    filter_upwards [log_pos, eventually_gt_atTop 0, hp.eventually_lt_const zero_lt_one,
      den.eventually_const_lt hgap, hk.eventually_lt (num.const_mul r) hcr]
      with m hl hm hp1 hD hR
    have hp0 : 0 < p m := by unfold p; positivity
    have gap : 0 < n m * p m - k m := by
      exact (div_pos_iff_of_pos_right hl).mp hD
    have hkn : k m < n m := Nat.cast_lt.mp
      ((sub_pos.mp gap).trans_le (mul_le_of_le_one_right (Nat.cast_nonneg _) hp1.le))
    rw [← mul_div_assoc] at hR
    have hratio := ((div_lt_div_iff_of_pos_right hl).mp hR).le
    simpa only [div_div_div_cancel_right₀ hl.ne'] using
      bin_tail_ratio_bounds (n m) (k m) (p m) r hkn hp0 hp1 hr0 hr1 hratio gap
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (num.div den' hgap.ne')
    (num.div den hgap.ne') (bounds.mono (fun _ h => h.1)) (bounds.mono (fun _ h => h.2))

theorem bin_tail_ratio (a c : ℝ) (hc : 0 < c) (hca : c < a) (k : ℕ → ℕ)
    (hk : Tendsto (fun m : ℕ => (k m : ℝ) / log m) atTop (𝓝 c)) :
    Tendsto (fun m : ℕ => binTail (m-1) (a * log m / m) (k m) /
      binMass (m-1) (a * log m / m) (k m)) atTop (𝓝 (a / (a-c))) := by
  refine bin_tail_ratio_of_size a c hc hca (fun m => m-1) k ?_ hk
  have hz : Tendsto (fun m : ℕ => 1 / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub hz
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [Nat.cast_pred hm, sub_div, div_self (by positivity : (m : ℝ) ≠ 0)]

end ClusterCuts
