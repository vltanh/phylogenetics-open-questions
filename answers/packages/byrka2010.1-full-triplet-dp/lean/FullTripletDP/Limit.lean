module

public import FullTripletDP.Deletion

@[expose] public section

namespace FullTripletDP

open Filter Topology

theorem choose3_cubic (n : ℕ) :
    6 * (choose3 n : ℝ) = (n : ℝ)^3 - 3 * n^2 + 2 * n := by
  have he := pair_scale n
  have h₁ : (n : ℝ) * choose2 n = 3 * choose3 n + 2 * choose2 n := by exact_mod_cast he.1
  have h₂ : 2 * (choose2 n : ℝ) + n = n * (n : ℝ) := by exact_mod_cast he.2
  nlinarith only [h₁, h₂, congrArg (fun x => (n : ℝ) * x) h₂]

private theorem triple_pos (n : ℕ) (h : 3 ≤ n) : 0 < (choose3 n : ℝ) := by
  have hp : 0 < (n : ℝ) * (n - 1) * (n - 2) := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast h
    exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  linarith only [choose3_cubic n, hp]

private theorem ratio_le (n : ℕ) : ratio n ≤ 2 := by
  unfold ratio
  split
  · exact le_rfl
  · rw [div_le_iff₀ (triple_pos n (by omega))]
    exact_mod_cast best_bound n

private theorem bdd_ratio : BddBelow (Set.range ratio) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  unfold ratio
  split <;> positivity

theorem ratio_antitone : Antitone ratio := by
  apply antitone_nat_of_succ_le
  intro n
  by_cases h : n < 3
  · rw [show ratio n = 2 by simp [ratio, h]]
    exact ratio_le _
  rw [ratio, ite_eq_right (by omega), ratio, ite_eq_right h,
    div_le_div_iff₀ (triple_pos _ (by omega)) (triple_pos _ (by omega))]
  have hb := delete_bound (n + 1)
  rw [Nat.add_sub_cancel] at hb
  have he : (n + 1) * choose3 (n + 1) =
      (n + 1) * choose3 n + 3 * choose3 (n + 1) := by
    rw [choose3]
    nlinarith only [(pair_scale n).1]
  have hz : best (n + 1) * choose3 n ≤ best n * choose3 (n + 1) := by
    apply Nat.le_of_mul_le_mul_left (c := n + 1) _ (by omega)
    nlinarith only [Nat.mul_le_mul_right (choose3 (n + 1)) hb,
      congrArg (fun x => x * best (n + 1)) he]
  exact_mod_cast hz

theorem normalized (n : ℕ) :
    ratio n * (choose3 n : ℝ) = best n := by
  by_cases h : n < 3
  · have hb := best_bound n
    interval_cases n <;> norm_num [choose2, choose3] at hb <;>
      simp [hb, choose3, choose2]
  rw [ratio, ite_eq_right h, div_mul_cancel₀ _ (triple_pos n (by omega)).ne']

theorem ratio_limit :
    Filter.Tendsto ratio Filter.atTop (nhds infExcess) ∧
    ∀ n, infExcess ≤ ratio n := by
  exact ⟨tendsto_atTop_ciInf ratio_antitone bdd_ratio, ciInf_le bdd_ratio⟩

theorem scaled_limit (m : ℕ) (h : 0 < m) :
    Filter.Tendsto (fun k : ℕ => 6 * (best (k * m) : ℝ) / (k : ℝ)^3)
      Filter.atTop (nhds (infExcess * (m : ℝ)^3)) := by
  have hr := ratio_limit.1.comp (tendsto_id.atTop_mul_const' h)
  have hk : Tendsto (fun k : ℕ => (k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hp : Tendsto (fun k : ℕ => (m : ℝ)^3 - 3 * (m : ℝ)^2 * (k : ℝ)⁻¹ +
      2 * m * ((k : ℝ)⁻¹)^2) atTop (𝓝 ((m : ℝ)^3)) := by
    simpa using ((tendsto_const_nhds (x := (m : ℝ)^3)).sub
      (hk.const_mul (3 * (m : ℝ)^2))).add ((hk.pow 2).const_mul (2 * (m : ℝ)))
  apply (hr.mul hp).congr'
  filter_upwards [eventually_ge_atTop 1] with k h₁
  have h₀ : (k : ℝ) ≠ 0 := by positivity
  change ratio (k * m) * _ = _
  rw [← normalized (k * m)]
  have he := choose3_cubic (k * m)
  push_cast at he
  field_simp
  nlinarith only [congrArg (fun x => ratio (k * m) * x) he]


theorem cubic_link (a b c d : ℕ) :
    6 * link a b c d + 3 * (d * (a + b + c) + a * c) = cubic a b c d := by
  unfold link cubic
  nlinarith only [congrArg (fun x => d * x) (pair_scale (a + b + c)).2,
    congrArg (fun x => c * x) (pair_scale a).2]

private theorem scaled_link (a b c d k : ℕ) (h : 0 < k) :
    6 * (link (k * a) (k * b) (k * c) (k * d) : ℝ) / (k : ℝ)^3 =
      (cubic a b c d : ℝ) -
        3 * ((d : ℝ) * (a + b + c) + a * c) * (k : ℝ)⁻¹ := by
  have he := congrArg (fun x : ℕ => (x : ℝ)) (cubic_link (k * a) (k * b) (k * c) (k * d))
  unfold cubic at *
  push_cast at *
  field_simp
  linarith only [he]

theorem variational_lower : ratioBound infExcess := by
  intro a b c d hs hd
  have hk : Tendsto (fun k : ℕ => (k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun k : ℕ => 6 * (link (k * a) (k * b) (k * c) (k * d) : ℝ) /
      (k : ℝ)^3) atTop (𝓝 (cubic a b c d : ℝ)) := by
    have hl := (tendsto_const_nhds (x := (cubic a b c d : ℝ))).sub
      (hk.const_mul (3 * ((d : ℝ) * (a + b + c) + a * c)))
    rw [mul_zero, sub_zero] at hl
    apply hl.congr'
    filter_upwards [eventually_ge_atTop 1] with k h
    exact (scaled_link _ _ _ _ k h).symm
  have hv : (cubic a b c d : ℝ) + infExcess * (d : ℝ)^3 ≤
      infExcess * ((↑(a + b + c + d) : ℝ)^3) := by
    apply le_of_tendsto_of_tendsto (hl.add (scaled_limit d hd))
      (scaled_limit (a + b + c + d) (by omega))
    filter_upwards [eventually_ge_atTop 1] with k h
    have hs' : 0 < k * a + k * b + k * c := by
      rw [← Nat.mul_add, ← Nat.mul_add]
      exact Nat.mul_pos h hs
    have hh := best_upper _ _ _ _ hs' (Nat.mul_pos h hd)
    rw [← add_div, ← mul_add]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [Nat.mul_add k (a + b + c), Nat.mul_add k (a + b), Nat.mul_add k a]
    exact_mod_cast hh
  push_cast at hv
  linarith only [hv]

theorem variational_upper (r : ℝ) (h : ratioBound r) (n : ℕ) :
    6 * (best n : ℝ) ≤ r * (n : ℝ)^3 := by
  have hr : 0 ≤ r := by
    have hh := h 1 0 0 1 (by decide) (by decide)
    norm_num [cubic] at hh
    linarith
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      by_cases hn : n ≤ 1
      · have hb := best_bound n
        interval_cases n <;> norm_num [choose2, choose3] at hb <;> simp [hb, hr]
      obtain ⟨a, b, c, d, rfl, hd, hl, he⟩ := best_witness n (by omega)
      have ht : 6 * (link a b c d : ℝ) ≤ cubic a b c d := by
        exact_mod_cast (Nat.le_add_right _ _).trans_eq (cubic_link a b c d)
      rw [he]
      push_cast
      linarith only [ht, ih d hl, h a b c d (by omega) hd]

theorem variational : IsLeast {r : ℝ | ratioBound r} infExcess := by
  refine ⟨variational_lower, ?_⟩
  intro r hr
  have h := scaled_limit 1 (by decide)
  simp only [Nat.cast_one, one_pow, mul_one] at h
  apply le_of_tendsto h
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [div_le_iff₀ (by positivity)]
  exact variational_upper r hr n

theorem fraction_lower (n : ℕ) :
    610426439486259105 / 1000000000000000000 < (1 + ratio n) / 3 := by
  have h := variational_lower 3874368186 665505207 2602689300 2857437307
    (by decide) (by decide)
  norm_num [cubic] at h
  linarith only [h, ratio_limit.2 n]

end FullTripletDP
