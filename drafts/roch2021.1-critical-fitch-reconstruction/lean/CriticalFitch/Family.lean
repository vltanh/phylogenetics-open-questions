import CriticalFitch.GeneralBranching

/-! Parameter family: arbitrarily accurate reconstruction at the critical value.
This is a mathematically audited proof draft; no Lean compilation has been run. -/

namespace CriticalFitch

private theorem family_den_pos (a n : ℕ) (ha : 4 ≤ a) :
    0 < ((n : ℝ) + (a : ℝ)) * (4 * ((n : ℝ) + (a : ℝ)) + 7 - (a : ℝ)) := by
  have ha' : (4 : ℝ) ≤ a := by exact_mod_cast ha
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact mul_pos (by linarith) (by linarith)

theorem family_theta_lower (a n : ℕ) (ha : 4 ≤ a) :
    (3 / 4 : ℝ) ≤ familyTheta a n := by
  have ha' : (4 : ℝ) ≤ a := by exact_mod_cast ha
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have ha0 : (0 : ℝ) ≤ a := by linarith
  unfold familyTheta
  rw [le_div_iff₀ (family_den_pos a n ha)]
  nlinarith [mul_nonneg ha0 hn, sq_nonneg (a : ℝ)]

theorem family_theta_upper (a n : ℕ) (ha : 4 ≤ a) :
    familyTheta a n ≤ familyTheta a 0 := by
  have ha' : (4 : ℝ) ≤ a := by exact_mod_cast ha
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have ha0 : (0 : ℝ) ≤ a := by linarith
  have hd0 : 0 < (a : ℝ) * (4 * (a : ℝ) + 7 - (a : ℝ)) := by
    simpa using family_den_pos a 0 ha
  unfold familyTheta
  simp only [Nat.cast_zero, zero_add]
  apply (div_le_div_iff₀ (family_den_pos a n ha) hd0).mpr
  have hid :
      3 * ((a : ℝ) + 1) ^ 2 *
          (((n : ℝ) + a) * (4 * ((n : ℝ) + a) + 7 - a)) -
        3 * ((n : ℝ) + a + 1) ^ 2 * ((a : ℝ) * (4 * a + 7 - a)) =
      3 * (n : ℝ) * (((n : ℝ) + a) * (a : ℝ) ^ 2 +
        ((n : ℝ) + a) * a + 4 * ((n : ℝ) + a) + 3 * a + 7) := by ring
  have hp : 0 ≤ 3 * (n : ℝ) * (((n : ℝ) + a) * (a : ℝ) ^ 2 +
        ((n : ℝ) + a) * a + 4 * ((n : ℝ) + a) + 3 * a + 7) := by positivity
  linarith only [hid, hp]

theorem family_theta_zero_lt_one (a : ℕ) (ha : 4 ≤ a) :
    familyTheta a 0 < 1 := by
  have ha' : (4 : ℝ) ≤ a := by exact_mod_cast ha
  have hd0 : 0 < (a : ℝ) * (4 * (a : ℝ) + 7 - (a : ℝ)) := by
    simpa using family_den_pos a 0 ha
  unfold familyTheta
  simp only [Nat.cast_zero, zero_add]
  rw [div_lt_iff₀ hd0]
  nlinarith

theorem family_delta_bounds (a n : ℕ) (ha : 4 ≤ a) :
    0 < familyDelta a n ∧ familyDelta a n ≤ 1 := by
  have ha' : (4 : ℝ) ≤ a := by exact_mod_cast ha
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hd : 0 < (n : ℝ) + a := by linarith
  unfold familyDelta
  constructor
  · exact div_pos (by linarith) hd
  · rw [div_le_iff₀ hd]
    linarith

theorem family_barrier_identity (a n : ℕ) (ha : 4 ≤ a) :
    familyDelta a n = familyTheta a n / 3 * familyDelta a (n + 1) *
      (4 - familyDelta a (n + 1)) := by
  have ha' : (4 : ℝ) ≤ a := by exact_mod_cast ha
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hN : (n : ℝ) + a ≠ 0 := ne_of_gt (by linarith)
  have hN1 : (n : ℝ) + 1 + a ≠ 0 := ne_of_gt (by linarith)
  have hN1' : (n : ℝ) + a + 1 ≠ 0 := ne_of_gt (by linarith)
  simp only [familyDelta, familyTheta, Nat.cast_add, Nat.cast_one]
  have hQ' : 7 + (a : ℝ) * 3 + (n : ℝ) * 4 ≠ 0 := ne_of_gt (by linarith)
  rw [show 4 * ((n : ℝ) + a) + 7 - a = 7 + (a : ℝ) * 3 + (n : ℝ) * 4 by ring]
  field_simp [hN, hN1, hN1', hQ']
  <;> ring

theorem family_barrier (a : ℕ) (ha : 4 ≤ a) :
    Barrier (familyTheta a) (familyDelta a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    exact ⟨family_theta_lower a n ha,
      (family_theta_upper a n ha).trans (family_theta_zero_lt_one a ha).le⟩
  · intro n
    exact ⟨(family_delta_bounds a n ha).1.le, (family_delta_bounds a n ha).2⟩
  · intro n
    exact (family_barrier_identity a n ha).le

theorem family_theta_tail (a n : ℕ) (ha : 4 ≤ a) :
    familyTheta a n ≤ (3 / 4 : ℝ) + ((a : ℝ) + 4) / ((n : ℝ) + 1) := by
  have ha' : (4 : ℝ) ≤ a := by exact_mod_cast ha
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have ha0 : (0 : ℝ) ≤ a := by linarith
  have hN : 0 < (n : ℝ) + a := by linarith
  have hN0 : (n : ℝ) + a ≠ 0 := ne_of_gt hN
  have hfirst : familyTheta a n ≤
      (3 / 4 : ℝ) + ((a : ℝ) + 4) / ((n : ℝ) + a) := by
    unfold familyTheta
    rw [div_le_iff₀ (family_den_pos a n ha)]
    have hc : ((3 / 4 : ℝ) + ((a : ℝ) + 4) / ((n : ℝ) + a)) *
        (((n : ℝ) + a) * (4 * ((n : ℝ) + a) + 7 - a)) =
      (3 / 4 : ℝ) * (((n : ℝ) + a) * (4 * ((n : ℝ) + a) + 7 - a)) +
        ((a : ℝ) + 4) * (4 * ((n : ℝ) + a) + 7 - a) := by
      field_simp [hN0]
      <;> ring
    rw [hc]
    have hp : 0 ≤ 9 * (a : ℝ) ^ 2 + 13 * (a : ℝ) * (n : ℝ) +
        73 * a + 61 * (n : ℝ) + 100 := by positivity
    nlinarith only [hp]
  have hquot : ((a : ℝ) + 4) / ((n : ℝ) + a) ≤
      ((a : ℝ) + 4) / ((n : ℝ) + 1) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    linarith
  exact hfirst.trans (add_le_add le_rfl hquot)

theorem family_branching (a : ℕ) (ha : 4 ≤ a) :
    IsGreatest {κ : ℝ | 0 < κ ∧ PositiveCutBound (familyTheta a) κ} (3 / 2) := by
  exact greatest_of_reciprocal_bound (familyTheta a) ((a : ℝ) + 4)
    (by positivity) (fun n => family_theta_lower a n ha)
    (fun n => family_theta_tail a n ha)

theorem family_accuracy (a : ℕ) (ha : 4 ≤ a) (t : Cut) :
    1 - 3 / (2 * (a : ℝ)) ≤ accuracy (familyTheta a) 0 t := by
  have ha' : (4 : ℝ) ≤ a := by exact_mod_cast ha
  have ha0 : (a : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have h := barrier_accuracy (familyTheta a) (familyDelta a) (family_barrier a ha) 0 t
  have heq : (1 + familyDelta a 0) / 2 = 1 - 3 / (2 * (a : ℝ)) := by
    simp only [familyDelta, Nat.cast_zero, zero_add]
    field_simp [ha0]
    <;> ring
  rwa [heq] at h

theorem family_noise_bounds (a : ℕ) (ha : 4 ≤ a) :
    0 < (1 - familyTheta a 0) / 2 ∧
      ∀ n, (1 - familyTheta a 0) / 2 ≤ (1 - familyTheta a n) / 2 ∧
        (1 - familyTheta a n) / 2 ≤ (1 / 8 : ℝ) := by
  refine ⟨by linarith [family_theta_zero_lt_one a ha], ?_⟩
  intro n
  constructor <;> linarith [family_theta_upper a n ha, family_theta_lower a n ha]

theorem arbitrarily_accurate_critical (ε : ℝ) (hε : 0 < ε) :
    ∃ a : ℕ, 4 ≤ a ∧
      (0 < (1 - familyTheta a 0) / 2 ∧
        ∀ n, (1 - familyTheta a 0) / 2 ≤ (1 - familyTheta a n) / 2 ∧
          (1 - familyTheta a n) / 2 ≤ (1 / 8 : ℝ)) ∧
      IsGreatest {κ : ℝ | 0 < κ ∧ PositiveCutBound (familyTheta a) κ} (3 / 2) ∧
      ∀ t : Cut, 1 - ε ≤ accuracy (familyTheta a) 0 t := by
  obtain ⟨a, ha⟩ := exists_nat_gt ((4 : ℝ) + 3 / (2 * ε))
  have hquot : 0 < (3 : ℝ) / (2 * ε) := by positivity
  have ha4 : (4 : ℝ) < a := by linarith
  have haNat : 4 ≤ a := by exact_mod_cast ha4.le
  have ha0 : 0 < (a : ℝ) := by linarith
  have hsmall : (3 : ℝ) / (2 * (a : ℝ)) < ε := by
    have hgt : (3 : ℝ) / (2 * ε) < (a : ℝ) := by linarith
    have hp := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mp hgt
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (a : ℝ))).mpr
    nlinarith only [hp]
  refine ⟨a, haNat, family_noise_bounds a haNat, family_branching a haNat, ?_⟩
  intro t
  exact (by linarith : 1 - ε ≤ 1 - 3 / (2 * (a : ℝ))).trans (family_accuracy a haNat t)

end CriticalFitch
