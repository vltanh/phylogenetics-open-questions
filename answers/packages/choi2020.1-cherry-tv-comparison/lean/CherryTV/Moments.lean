import CherryTV.Laws

namespace CherryTV

lemma mean_succ (N : ℕ) (p : Mass) :
    mean (N + 1) p = mean N p + ((N : ℝ) + 2) * p (N + 1) := by
  unfold mean
  rw [Finset.sum_range_succ]
  push_cast
  ring

lemma mean_shift (N : ℕ) (p : Mass) :
    mean (N + 1) (shift p) = mean N p + mass N p := by
  change (∑ k ∈ Finset.range ((N + 1) + 1), ((k : ℝ) + 1) * shift p k) = _
  rw [Finset.sum_range_succ']
  simp only [shift, zero_mul, mul_zero, add_zero, Nat.cast_add, Nat.cast_one]
  unfold mean mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma mass_birth (n : ℕ) (d : ℝ) (p : Mass) :
    mass n (birth n d p) = ((n : ℝ) * mass n p - 2 * mean n p) / d := by
  calc
    mass n (birth n d p) = ∑ k ∈ Finset.range (n + 1),
        ((n : ℝ) / d * p k - 2 / d * (((k : ℝ) + 1) * p k)) := by
          apply Finset.sum_congr rfl
          intro k _
          dsimp [birth]
          ring
    _ = (n : ℝ) / d * mass n p - 2 / d * mean n p := by
          simp only [mass, mean, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = _ := by ring

theorem advance_mean {n : ℕ} {d : ℝ} {p : Mass} (hp : IsLaw n p) :
    mean (n + 1) (advance n d p) = mean n p + ((n : ℝ) - 2 * mean n p) / d := by
  have hz : stay n d p (n + 1) = 0 := by
    simp [stay, support_zero hp.2.1 (by omega : n < n + 1)]
  calc
    mean (n + 1) (advance n d p) =
        mean (n + 1) (stay n d p) + mean (n + 1) (shift (birth n d p)) := by
          simp [mean, advance, mul_add, Finset.sum_add_distrib]
    _ = mean n (stay n d p) + mean n (birth n d p) + mass n (birth n d p) := by
          rw [mean_succ, hz, mul_zero, add_zero, mean_shift]
          ring
    _ = mean n p + mass n (birth n d p) := by
          congr 1
          unfold mean
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro k _
          dsimp [stay, birth]
          ring
    _ = _ := by rw [mass_birth, hp.2.2, mul_one]

/-- The published rooted PDA mean, derived from the concrete recurrence. -/
theorem rootP_mean (t : ℕ) :
    mean (t + 2) (rootP t) =
      ((t : ℝ) + 2) * (t + 1) / (2 * (2 * t + 1)) := by
  induction t with
  | zero => norm_num [rootP, mean, point, Finset.sum_range_succ]
  | succ t ih =>
    rw [rootP, show (t + 1) + 2 = (t + 2) + 1 by omega]
    have hm := advance_mean (rootP_law t) (d := 2 * ((t : ℝ) + 2) - 1)
    simp only [Nat.cast_add, Nat.cast_ofNat] at hm
    rw [hm, ih]
    push_cast
    have h1 : 2 * (t : ℝ) + 1 ≠ 0 := by positivity
    have h3 : 2 * (t : ℝ) + 3 ≠ 0 := by positivity
    have hd : 2 * ((t : ℝ) + 2) - 1 ≠ 0 := by nlinarith [Nat.cast_nonneg (α := ℝ) t]
    field_simp
    <;> ring_nf
    <;> field_simp
    <;> ring

/-- The published unrooted PDA mean, derived from the concrete recurrence. -/
theorem unrootP_mean (t : ℕ) :
    mean (t + 4) (unrootP t) =
      ((t : ℝ) + 4) * (t + 3) / (2 * (2 * t + 3)) := by
  induction t with
  | zero => norm_num [unrootP, mean, point, Finset.sum_range_succ]
  | succ t ih =>
    rw [unrootP, show (t + 1) + 4 = (t + 4) + 1 by omega]
    have hm := advance_mean (unrootP_law t) (d := 2 * ((t : ℝ) + 4) - 3)
    simp only [Nat.cast_add, Nat.cast_ofNat] at hm
    rw [hm, ih]
    push_cast
    have h3 : 2 * (t : ℝ) + 3 ≠ 0 := by positivity
    have h5 : 2 * (t : ℝ) + 5 ≠ 0 := by positivity
    have hd : 2 * ((t : ℝ) + 4) - 3 ≠ 0 := by nlinarith [Nat.cast_nonneg (α := ℝ) t]
    field_simp
    <;> ring_nf
    <;> field_simp
    <;> ring

theorem pda_mean_gap (t : ℕ) :
    mean (t + 4) (unrootP t) - mean (t + 4) (rootP (t + 2)) =
      ((t : ℝ) + 4) * (t + 3) / ((2 * t + 3) * (2 * t + 5)) := by
  have hr := rootP_mean (t + 2)
  have he : t + 2 + 2 = t + 4 := by omega
  rw [he] at hr
  rw [unrootP_mean, hr]
  push_cast
  have h3 : 2 * (t : ℝ) + 3 ≠ 0 := by positivity
  have h5 : 2 * (t : ℝ) + 5 ≠ 0 := by positivity
  field_simp
  <;> ring

end CherryTV
