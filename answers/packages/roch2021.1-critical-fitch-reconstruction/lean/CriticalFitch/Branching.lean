import CriticalFitch.Weights

namespace CriticalFitch

theorem critical_mass (n : ℕ) (t : Cut) :
    1 ≤ cutMass criticalTheta (3 / 2) n t := by
  induction t generalizing n with
  | leaf => simp [cutMass]
  | fork l r hl hr =>
      have hL := hl (n + 1)
      have hR := hr (n + 1)
      have hθ := theta_lower n
      have hsum : 2 ≤ cutMass criticalTheta (3 / 2) (n + 1) l +
          cutMass criticalTheta (3 / 2) (n + 1) r := by linarith
      have hprod := mul_le_mul_of_nonneg_left hsum
        (by linarith : 0 ≤ criticalTheta n / (3 / 2))
      dsimp [cutMass]
      nlinarith only [hprod, hθ]

theorem mass_level (θ : ℕ → ℝ) (κ : ℝ) (n k : ℕ) :
    cutMass θ κ n (levelCut k) = levelMass θ κ n k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
      simp only [levelCut, cutMass, levelMass, ih]
      ring

theorem level_factor (θ : ℕ → ℝ) (κ : ℝ) (n k m : ℕ) :
    levelMass θ κ n (k + m) = levelMass θ κ n k * levelMass θ κ (n + k) m := by
  induction k generalizing n with
  | zero => simp [levelMass]
  | succ k ih =>
      simp only [Nat.succ_add, levelMass]
      rw [ih]
      simp [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, mul_assoc]

private theorem level_positive (κ : ℝ) (hκ : 0 < κ) (n k : ℕ) :
    0 < levelMass criticalTheta κ n k := by
  induction k generalizing n with
  | zero => norm_num [levelMass]
  | succ k ih =>
      exact mul_pos (div_pos (by linarith [theta_lower n]) hκ) (ih (n + 1))

theorem contracting_tail (κ : ℝ) (hκ : (3 / 2 : ℝ) < κ) :
    ∃ N : ℕ, ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      ∀ n, N ≤ n → 2 * criticalTheta n / κ ≤ r := by
  have hκ0 : 0 < κ := by linarith
  have hg : 0 < κ - 3 / 2 := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / (κ - 3 / 2))
  refine ⟨N, (κ + 3 / 2) / (2 * κ), ?_, ?_, ?_⟩
  · exact div_pos (by linarith) (by positivity)
  · rw [div_lt_iff₀ (by positivity : 0 < 2 * κ)]
    linarith
  · intro n hn
    have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hden : 0 < (n : ℝ) + 4 := by positivity
    have hN' : 4 < (N : ℝ) * (κ - 3 / 2) := (div_lt_iff₀ hg).mp hN
    have hmono := mul_le_mul_of_nonneg_right hcast hg.le
    have hδ : criticalDelta n < (κ - 3 / 2) / 4 := by
      unfold criticalDelta
      rw [div_lt_iff₀ hden]
      nlinarith only [hN', hmono, hg]
    have hθ := theta_tail_bound n
    rw [div_le_iff₀ hκ0]
    have hcancel : ((κ + 3 / 2) / (2 * κ)) * κ = (κ + 3 / 2) / 2 := by
      field_simp [ne_of_gt hκ0]
      <;> ring
    rw [hcancel]
    linarith

private theorem level_tail_bound (κ r : ℝ) (hκ : 0 < κ) (hr : 0 ≤ r) (N : ℕ)
    (hstep : ∀ n, N ≤ n → 2 * criticalTheta n / κ ≤ r)
    (m n : ℕ) (hn : N ≤ n) : levelMass criticalTheta κ n m ≤ r ^ m := by
  induction m generalizing n with
  | zero => simp [levelMass]
  | succ m ih =>
      have hi := ih (n + 1) (by omega)
      have ha : 0 ≤ 2 * criticalTheta n / κ := by
        exact div_nonneg (by linarith [theta_lower n]) hκ.le
      calc
        levelMass criticalTheta κ n (m + 1)
            = (2 * criticalTheta n / κ) * levelMass criticalTheta κ (n + 1) m := rfl
        _ ≤ (2 * criticalTheta n / κ) * r ^ m := mul_le_mul_of_nonneg_left hi ha
        _ ≤ r * r ^ m := mul_le_mul_of_nonneg_right (hstep n hn) (pow_nonneg hr m)
        _ = r ^ (m + 1) := by rw [pow_succ]; ring

theorem above_critical_small_cut (κ ε : ℝ) (hκ : (3 / 2 : ℝ) < κ) (hε : 0 < ε) :
    ∃ k : ℕ, cutMass criticalTheta κ 0 (levelCut k) < ε := by
  obtain ⟨N, r, hr0, hr1, htail⟩ := contracting_tail κ hκ
  have hκ0 : 0 < κ := by linarith
  have hA : 0 < levelMass criticalTheta κ 0 N := level_positive κ hκ0 0 N
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one
    (div_pos hε hA) hr1
  refine ⟨N + m, ?_⟩
  rw [mass_level, level_factor]
  simp only [Nat.zero_add]
  have hb := level_tail_bound κ r hκ0 hr0.le N htail m N (le_refl N)
  have hp : levelMass criticalTheta κ 0 N * r ^ m < ε := by
    have hh := (lt_div_iff₀ hA).mp hm
    nlinarith only [hh]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb hA.le) hp

theorem above_critical_no_bound (κ : ℝ) (hκ : (3 / 2 : ℝ) < κ) :
    ¬ PositiveCutBound criticalTheta κ := by
  rintro ⟨ε, hε, hbound⟩
  obtain ⟨k, hk⟩ := above_critical_small_cut κ ε hκ hε
  exact (not_lt_of_ge (hbound (levelCut k))) hk

theorem critical_greatest :
    IsGreatest {κ : ℝ | 0 < κ ∧ PositiveCutBound criticalTheta κ} (3 / 2) := by
  constructor
  · refine ⟨by norm_num, 1, zero_lt_one, ?_⟩
    intro t
    exact critical_mass 0 t
  · intro κ hκ
    by_contra h
    exact above_critical_no_bound κ (lt_of_not_ge h) hκ.2

end CriticalFitch
