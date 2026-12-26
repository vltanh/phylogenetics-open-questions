import CherryTV.Gradient
import CherryTV.Moments

namespace CherryTV

lemma centered_sum (N : ℕ) (p q : Mass) (c : ℝ) :
    (∑ k ∈ Finset.range (N + 1), (((k : ℝ) + 1) - c) * (q k - p k)) =
      mean N q - mean N p - c * (mass N q - mass N p) := by
  calc
    _ = ∑ k ∈ Finset.range (N + 1),
        (((k : ℝ) + 1) * q k - ((k : ℝ) + 1) * p k - c * (q k - p k)) := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by
      simp only [mean, mass, Finset.sum_sub_distrib, Finset.mul_sum, mul_sub]

/-- Mean separation divided by the common support width is a TV lower bound. -/
theorem mean_gap_le_width_tv {n : ℕ} {p q : Mass}
    (hn : 2 ≤ n) (hp : IsLaw n p) (hq : IsLaw n q) :
    mean n q - mean n p ≤ ((n : ℝ) / 2 - 1) * tv n p q := by
  let c : ℝ := ((n : ℝ) + 2) / 4
  let w : ℝ := ((n : ℝ) - 2) / 4
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hw : 0 ≤ w := by dsimp [w]; linarith
  have hterm : ∀ (k : ℕ), (((k : ℝ) + 1) - c) * (q k - p k) ≤ w * |p k - q k| := by
    intro k
    by_cases hk : n < 2 * (k + 1)
    · simp [hp.2.1 k hk, hq.2.1 k hk]
    · have hkr : 2 * ((k : ℝ) + 1) ≤ n := by
        exact_mod_cast (Nat.le_of_not_gt hk)
      have hka : |((k : ℝ) + 1) - c| ≤ w := by
        rw [abs_le]
        dsimp [c, w]
        constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) k]
      calc
        _ ≤ |(((k : ℝ) + 1) - c) * (q k - p k)| := le_abs_self _
        _ = |((k : ℝ) + 1) - c| * |p k - q k| := by rw [abs_mul, abs_sub_comm (q k) (p k)]
        _ ≤ _ := mul_le_mul_of_nonneg_right hka (abs_nonneg _)
  calc
    mean n q - mean n p =
        ∑ k ∈ Finset.range (n + 1), (((k : ℝ) + 1) - c) * (q k - p k) := by
          rw [centered_sum, hp.2.2, hq.2.2]
          ring
    _ ≤ ∑ k ∈ Finset.range (n + 1), w * |p k - q k| :=
          Finset.sum_le_sum (fun k _ => hterm k)
    _ = ((n : ℝ) / 2 - 1) * tv n p q := by
          rw [← Finset.mul_sum]
          unfold tv w
          ring

theorem pda_lower_bound (t : ℕ) : pBound t ≤ pDistance t := by
  have hp : IsLaw (t + 4) (rootP (t + 2)) := by
    simpa [Nat.add_assoc] using rootP_law (t + 2)
  have h := mean_gap_le_width_tv (by omega : 2 ≤ t + 4) hp (unrootP_law t)
  rw [pda_mean_gap] at h
  have hw : 0 < ((t : ℝ) + 2) / 2 := by positivity
  have he : pBound t * (((t : ℝ) + 2) / 2) =
      ((t : ℝ) + 4) * (t + 3) / ((2 * t + 3) * (2 * t + 5)) := by
    unfold pBound
    have h2 : (t : ℝ) + 2 ≠ 0 := by positivity
    have h3 : 2 * (t : ℝ) + 3 ≠ 0 := by positivity
    have h5 : 2 * (t : ℝ) + 5 ≠ 0 := by positivity
    field_simp
    <;> ring
  apply (mul_le_mul_iff_left₀ hw).mp
  rw [he]
  convert h using 1 <;> simp [pDistance, Nat.cast_add, Nat.cast_ofNat] <;> ring

theorem bounds_strictly_separated (t : ℕ) : yBound t < pBound t := by
  have hx : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  unfold yBound pBound
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  have h : 0 < 2 * ((t : ℝ) + 2) * (t ^ 3 + 2 * t ^ 2 + t + 6) := by positivity
  nlinarith

/-- Choi--Thompson--Wu's comparison, strictly, for every n = t + 4. -/
theorem cherry_tv_comparison (t : ℕ) :
    yDistance t ≤ yBound t ∧ yBound t < pBound t ∧ pBound t ≤ pDistance t :=
  ⟨yule_upper_bound t, bounds_strictly_separated t, pda_lower_bound t⟩

theorem yule_strictly_below_pda (t : ℕ) : yDistance t < pDistance t := by
  exact lt_of_le_of_lt (yule_upper_bound t)
    (lt_of_lt_of_le (bounds_strictly_separated t) (pda_lower_bound t))

/-- A direct epsilon certificate for convergence, with no asymptotic assumptions. -/
theorem yule_epsilon_bound (t : ℕ) (ε : ℝ) (hε : 0 < ε)
    (ht : 4 / ε < ((t : ℝ) + 3) * (t + 2)) : yDistance t < ε := by
  apply lt_of_le_of_lt (yule_upper_bound t)
  unfold yBound
  apply (div_lt_iff₀ (by positivity)).2
  have h := (div_lt_iff₀ hε).1 ht
  nlinarith

theorem yule_distance_tends_to_zero :
    Filter.Tendsto yDistance Filter.atTop (nhds 0) := by
  have hden : Filter.Tendsto
      (fun t : ℕ => ((t : ℝ) + 3) * (t + 2)) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop_mono
      (f := fun t : ℕ => (t : ℝ)) (fun t => ?_) tendsto_natCast_atTop_atTop
    nlinarith [Nat.cast_nonneg (α := ℝ) t, sq_nonneg (t : ℝ)]
  have hlim : Filter.Tendsto yBound Filter.atTop (nhds 0) :=
    hden.const_div_atTop 4
  apply squeeze_zero _ yule_upper_bound hlim
  intro t
  unfold yDistance tv
  exact div_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (by norm_num)

end CherryTV
