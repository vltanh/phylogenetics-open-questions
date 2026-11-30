import PIPLength.Paths

namespace PIPLength

noncomputable section

theorem profile_three (R : ℝ) :
    lengthProfile 3 R 3 = 1 / 6 ∧ lengthProfile 3 R 4 = 1 / 24 ∧
    lengthProfile 3 R 5 = R / 120 ∧ lengthProfile 3 R 6 = 1 / 720 := by
  norm_num [lengthProfile]

theorem profile_initial {n : ℕ} (hn : 2 ≤ n) (R : ℝ) :
    lengthProfile n R n = 1 / (n.factorial : ℝ) := by
  have hne : n ≠ 2 * n - 1 := by omega
  simp [lengthProfile, hne]

theorem profile_ordinary_bound {n k : ℕ} (hk : n ≤ k) (R : ℝ)
    (hne : k ≠ 2 * n - 1) :
    lengthProfile n R k ≤ 1 / (n.factorial : ℝ) := by
  have hf : (n.factorial : ℝ) ≤ (k.factorial : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le hk)
  simp only [lengthProfile, if_neg hne]
  exact one_div_le_one_div_of_le (by positivity) hf

theorem profile_strict_decline {n k : ℕ} (hn : 2 ≤ n)
    (hk₁ : n ≤ k) (hk₂ : k + 1 < 2 * n - 1) (R : ℝ) :
    lengthProfile n R (k + 1) < lengthProfile n R k := by
  have hne₁ : k ≠ 2 * n - 1 := by omega
  have hne₂ : k + 1 ≠ 2 * n - 1 := by omega
  have hf : k.factorial < (k + 1).factorial :=
    (Nat.factorial_lt (show 0 < k by omega)).mpr (by omega)
  simp only [lengthProfile, if_neg hne₁, if_neg hne₂]
  exact one_div_lt_one_div_of_lt (by positivity) (Nat.cast_lt.mpr hf)

theorem hidden_peak_unique {n : ℕ} {R : ℝ} (hn : 2 ≤ n)
    (hR : ((2 * n - 1).factorial : ℝ) / (n.factorial : ℝ) < R) :
    ∀ k, n ≤ k → k ≤ 2 * n → k ≠ 2 * n - 1 →
      lengthProfile n R k < lengthProfile n R (2 * n - 1) := by
  have hf₁ : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hf₂ : (0 : ℝ) < ((2 * n - 1).factorial : ℝ) := by positivity
  have hcross := (div_lt_iff₀ hf₁).mp hR
  have hjump : (1 : ℝ) / (n.factorial : ℝ) <
      R / ((2 * n - 1).factorial : ℝ) := by
    apply (div_lt_div_iff₀ hf₁ hf₂).mpr
    simpa using hcross
  intro k hk₁ hk₂ hne
  calc
    lengthProfile n R k ≤ 1 / (n.factorial : ℝ) :=
      profile_ordinary_bound hk₁ R hne
    _ < R / ((2 * n - 1).factorial : ℝ) := hjump
    _ = lengthProfile n R (2 * n - 1) := by simp [lengthProfile]

theorem three_not_unimodal {R : ℝ} (hR : 20 < R) :
    ¬UnimodalOn (lengthProfile 3 R) 3 6 := by
  rcases profile_three R with ⟨h₃, h₄, h₅, h₆⟩
  rintro ⟨mode, hlow, hhigh, hinc, hdec⟩
  by_cases hm : 4 ≤ mode
  · have h := hinc 3 4 (by omega) (by omega) hm
    rw [h₃, h₄] at h
    norm_num at h
  · have h := hdec 3 5 (by omega) (by omega) (by omega)
    rw [h₃, h₅] at h
    linarith

theorem three_global_peak {R : ℝ} (hR : 20 < R) :
    ∀ k, 3 ≤ k → k ≤ 6 → k ≠ 5 →
      lengthProfile 3 R k < lengthProfile 3 R 5 := by
  have h : ((2 * 3 - 1).factorial : ℝ) / ((3 : ℕ).factorial : ℝ) < R := by
    norm_num
    exact hR
  simpa using hidden_peak_unique (n := 3) (by omega) h

theorem first_drop_ratio (R : ℝ) :
    lengthProfile 3 R 5 / lengthProfile 3 R 3 = R / 20 := by
  rcases profile_three R with ⟨h₃, h₄, h₅, h₆⟩
  rw [h₃, h₅]
  ring

theorem first_drop_unbounded (C : ℝ) (hC : 0 < C) :
    ∃ R : ℝ, 20 < R ∧ ¬UnimodalOn (lengthProfile 3 R) 3 6 ∧
      C * lengthProfile 3 R 3 < lengthProfile 3 R 5 := by
  let R := 40 * (C + 1)
  have hR : 20 < R := by dsimp [R]; linarith
  refine ⟨R, hR, three_not_unimodal hR, ?_⟩
  rcases profile_three R with ⟨h₃, h₄, h₅, h₆⟩
  rw [h₃, h₅]
  dsimp [R]
  nlinarith

theorem delayed_parameter_positive {n : ℕ} (hn : 1 ≤ n) : 1 < delayedR n := by
  have hf : (n.factorial : ℝ) ≤ ((2 * n - 1).factorial : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le (by omega))
  have hnpos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  unfold delayedR
  apply (lt_div_iff₀ hnpos).mpr
  nlinarith

theorem delayed_peak_twice {n : ℕ} (hn : 2 ≤ n) :
    lengthProfile n (delayedR n) (2 * n - 1) =
      2 * lengthProfile n (delayedR n) n := by
  rw [profile_initial hn]
  have hf₁ : (n.factorial : ℝ) ≠ 0 := by positivity
  have hf₂ : ((2 * n - 1).factorial : ℝ) ≠ 0 := by positivity
  simp only [lengthProfile, if_pos rfl, delayedR]
  field_simp [hf₁, hf₂] <;> ring

theorem no_fixed_patience (h : ℕ) (hh : 1 ≤ h) :
    ∃ n : ℕ, ∃ R : ℝ, 2 ≤ n ∧ 1 < R ∧
      (∀ j, j < h → lengthProfile n R (n + j + 1) < lengthProfile n R (n + j)) ∧
      lengthProfile n R (n + h + 1) = 2 * lengthProfile n R n := by
  let n := h + 2
  have hn : 2 ≤ n := by dsimp [n]; omega
  refine ⟨n, delayedR n, hn, delayed_parameter_positive (by omega), ?_, ?_⟩
  · intro j hj
    apply profile_strict_decline hn (by omega)
    dsimp [n]
    omega
  · have he : n + h + 1 = 2 * n - 1 := by dsimp [n]; omega
    rw [he]
    exact delayed_peak_twice hn

end
end PIPLength
