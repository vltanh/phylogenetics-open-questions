import CriticalFitch.Branching

namespace CriticalFitch

private theorem general_critical_mass (θ : ℕ → ℝ)
    (hlo : ∀ n, (3 / 4 : ℝ) ≤ θ n) (n : ℕ) (t : Cut) :
    1 ≤ cutMass θ (3 / 2) n t := by
  induction t generalizing n with
  | leaf => simp [cutMass]
  | fork l r hl hr =>
      have hL := hl (n + 1)
      have hR := hr (n + 1)
      have hsum : 2 ≤ cutMass θ (3 / 2) (n + 1) l +
          cutMass θ (3 / 2) (n + 1) r := by linarith
      have hprod := mul_le_mul_of_nonneg_left hsum
        (by linarith [hlo n] : 0 ≤ θ n / (3 / 2))
      dsimp [cutMass]
      nlinarith only [hprod, hlo n]

private theorem general_level_positive (θ : ℕ → ℝ)
    (hlo : ∀ n, (3 / 4 : ℝ) ≤ θ n) (κ : ℝ) (hκ : 0 < κ) (n k : ℕ) :
    0 < levelMass θ κ n k := by
  induction k generalizing n with
  | zero => norm_num [levelMass]
  | succ k ih =>
      exact mul_pos (div_pos (by linarith [hlo n]) hκ) (ih (n + 1))

private theorem general_tail (θ : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (htail : ∀ n, θ n ≤ (3 / 4 : ℝ) + C / ((n : ℝ) + 1))
    (κ : ℝ) (hκ : (3 / 2 : ℝ) < κ) :
    ∃ N : ℕ, ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      ∀ n, N ≤ n → 2 * θ n / κ ≤ r := by
  have hκ0 : 0 < κ := by linarith
  have hg : 0 < κ - 3 / 2 := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * C / (κ - 3 / 2))
  refine ⟨N, (κ + 3 / 2) / (2 * κ), ?_, ?_, ?_⟩
  · exact div_pos (by linarith) (by positivity)
  · rw [div_lt_iff₀ (by positivity : 0 < 2 * κ)]
    linarith
  · intro n hn
    have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hden : 0 < (n : ℝ) + 1 := by positivity
    have hN' : 4 * C < (N : ℝ) * (κ - 3 / 2) := (div_lt_iff₀ hg).mp hN
    have hmono := mul_le_mul_of_nonneg_right hcast hg.le
    have hδ : C / ((n : ℝ) + 1) < (κ - 3 / 2) / 4 := by
      rw [div_lt_iff₀ hden]
      nlinarith only [hN', hmono, hg]
    have hθ := htail n
    rw [div_le_iff₀ hκ0]
    have hcancel : ((κ + 3 / 2) / (2 * κ)) * κ = (κ + 3 / 2) / 2 := by
      field_simp [ne_of_gt hκ0]
      <;> ring
    rw [hcancel]
    linarith

private theorem general_level_bound (θ : ℕ → ℝ)
    (hlo : ∀ n, (3 / 4 : ℝ) ≤ θ n) (κ r : ℝ) (hκ : 0 < κ) (hr : 0 ≤ r) (N : ℕ)
    (hstep : ∀ n, N ≤ n → 2 * θ n / κ ≤ r)
    (m n : ℕ) (hn : N ≤ n) : levelMass θ κ n m ≤ r ^ m := by
  induction m generalizing n with
  | zero => simp [levelMass]
  | succ m ih =>
      have hi := ih (n + 1) (by omega)
      have ha : 0 ≤ 2 * θ n / κ := div_nonneg (by linarith [hlo n]) hκ.le
      calc
        levelMass θ κ n (m + 1)
            = (2 * θ n / κ) * levelMass θ κ (n + 1) m := rfl
        _ ≤ (2 * θ n / κ) * r ^ m := mul_le_mul_of_nonneg_left hi ha
        _ ≤ r * r ^ m := mul_le_mul_of_nonneg_right (hstep n hn) (pow_nonneg hr m)
        _ = r ^ (m + 1) := by rw [pow_succ]; ring

theorem greatest_of_reciprocal_bound (θ : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (hlo : ∀ n, (3 / 4 : ℝ) ≤ θ n)
    (htail : ∀ n, θ n ≤ (3 / 4 : ℝ) + C / ((n : ℝ) + 1)) :
    IsGreatest {κ : ℝ | 0 < κ ∧ PositiveCutBound θ κ} (3 / 2) := by
  constructor
  · refine ⟨by norm_num, 1, zero_lt_one, ?_⟩
    exact general_critical_mass θ hlo 0
  · intro κ hmem
    by_contra hnot
    have hκ : (3 / 2 : ℝ) < κ := lt_of_not_ge hnot
    have hκ0 : 0 < κ := by linarith
    rcases hmem.2 with ⟨ε, hε, hbound⟩
    obtain ⟨N, r, hr0, hr1, hstep⟩ := general_tail θ C hC htail κ hκ
    have hA := general_level_positive θ hlo κ hκ0 0 N
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hε hA) hr1
    have hb := general_level_bound θ hlo κ r hκ0 hr0.le N hstep m N (le_refl N)
    have hsmall : cutMass θ κ 0 (levelCut (N + m)) < ε := by
      rw [mass_level, level_factor]
      simp only [Nat.zero_add]
      have hp : levelMass θ κ 0 N * r ^ m < ε := by
        have hh := (lt_div_iff₀ hA).mp hm
        nlinarith only [hh]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb hA.le) hp
    exact (not_lt_of_ge (hbound (levelCut (N + m)))) hsmall

end CriticalFitch
