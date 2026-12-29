import Padding.Bounds

noncomputable section

namespace Padding

open Filter

theorem witness_valid_at_padding (m : ℕ) (hm : 100 ≤ m) :
    valid (witnessParams m (2^m)) := by
  have hN : 0 < (2 : ℕ)^m := by positivity
  have hbig := power_padding_bound m hm
  have hbigR : 40000*(m : ℝ)^2 ≤ ((2^m : ℕ) : ℝ) := by exact_mod_cast hbig
  have hmR : 100 ≤ (m : ℝ) := by exact_mod_cast hm
  have hNR : 0 < ((2^m : ℕ) : ℝ) := by exact_mod_cast hN
  apply witness_valid m (2^m) hN
  apply (div_le_iff₀ hNR).mpr
  nlinarith

/-- The paper's exact, finite-size counterexample, with the actual CFN likelihood. -/
theorem exponential_conflict (m : ℕ) (hm : 100 ≤ m) :
    (∀ T : Topology, T ≠ .t1 → parsimony .t1 m (2^m) < parsimony T m (2^m)) ∧
    valid (witnessParams m (2^m)) ∧
    ∀ p : Params, valid p →
      likelihood .t1 m (2^m) p < likelihood .t2 m (2^m) (witnessParams m (2^m)) := by
  refine ⟨fun T hT => unique_parsimony m (2^m) T hT,
    witness_valid_at_padding m hm, ?_⟩
  intro p hp
  rw [witness_likelihood]
  exact lt_of_le_of_lt (likelihood_upper m (2^m) (by positivity) p hp)
    (scalar_separation m hm)

theorem no_recovery_at_padding (m : ℕ) (hm : 100 ≤ m) : ¬RecoversMP m (2^m) := by
  intro h
  obtain ⟨p, hp, hmax⟩ := h
  have hconflict := exponential_conflict m hm
  have hle := hmax .t2 (witnessParams m (2^m)) hconflict.2.1
  exact (not_lt_of_ge hle) (hconflict.2.2 p hp)

/-- Every uniform eventual threshold exceeds `2^m` at original length `4*m+1`. -/
theorem eventual_threshold_lower (B : ℕ → ℕ) (hB : FamilyThreshold B)
    (m : ℕ) (hm : 100 ≤ m) : 2^m < B (4*m+1) := by
  by_contra h
  have hle : B (4*m+1) ≤ 2^m := le_of_not_gt h
  exact no_recovery_at_padding m hm (hB m (2^m) hle)

/-- No polynomial bound can be a uniform eventual sufficient padding threshold. -/
theorem no_polynomial_threshold (C : ℝ) (d : ℕ) (hC : 0 ≤ C) :
    ¬∃ B : ℕ → ℕ, FamilyThreshold B ∧
      ∀ L : ℕ, 1 ≤ L → (B L : ℝ) ≤ C*(L : ℝ)^d := by
  rintro ⟨B, hB, hpoly⟩
  have hev := eventually_polynomial_lt_padding (C*(5 : ℝ)^d) d
  obtain ⟨m, hm, hdom⟩ := ((eventually_ge_atTop (100 : ℕ)).and hev).exists
  have hmR : 100 ≤ (m : ℝ) := by exact_mod_cast hm
  have hlen : ((4*m+1 : ℕ) : ℝ) ≤ 5*(m : ℝ) := by
    push_cast
    linarith
  have hp : (B (4*m+1) : ℝ) < (2 : ℝ)^m := by
    calc
      _ ≤ C*(((4*m+1 : ℕ) : ℝ))^d := hpoly (4*m+1) (by omega)
      _ ≤ C*(5*(m : ℝ))^d := by gcongr
      _ = (C*(5 : ℝ)^d)*(m : ℝ)^d := by rw [mul_pow]; ring
      _ < (2 : ℝ)^m := hdom
  have hl : (2 : ℝ)^m < (B (4*m+1) : ℝ) := by
    exact_mod_cast eventual_threshold_lower B hB m hm
  exact (not_lt_of_ge hl.le) hp

end Padding
