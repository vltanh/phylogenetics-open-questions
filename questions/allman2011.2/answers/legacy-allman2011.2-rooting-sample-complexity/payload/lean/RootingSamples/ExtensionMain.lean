import RootingSamples.Expansion
import RootingSamples.CollapseTail
import RootingSamples.SignTest

open scoped BigOperators

namespace RootingSamples

variable {β : Type*} [Fintype β]

/-- The isolation-stem cost and the full-observation lower bound in one statement. -/
theorem isolated_clade_lower {X Y r δ stem : ℝ} (h : Valid X Y r)
    {K : Fin 15 → β → ℝ} {b₀ b₁ : β → ℝ} (hK : Channel K)
    (hb₀ : Distribution b₀) (hb₁ : Distribution b₁) (hδ : 0 ≤ δ)
    (hcollapse : δ ≤ 3 * Real.exp (-stem))
    (hstem : Real.log (72 / Signal X Y r) ≤ stem)
    (m : ℕ) (test : Sample β m → ℝ) (htest : Test test) :
    (1 - Signal X Y r / 12) ^ (2 * m) / 4 ≤
      WorstError
        (sampleLaw (contaminated δ (channelLaw (leftLaw X Y r) K) b₀) m)
        (sampleLaw (contaminated δ (channelLaw (rightLaw X Y r) K) b₁) m) test := by
  exact expanded_budget_lower h hK hb₀ hb₁ hδ
    (isolation_stem_budget (signal_bounds h).1 hstem hcollapse) m test htest

/-- Explicit finite-law process boundary: common conditional channel, arbitrary
exceptional laws, collapse tail, and exact representative marginal.  The output
alphabet is unrestricted; the proof retains every output in all lower bounds. -/
theorem isolated_expansion_bounds {X Y r δ stem : ℝ} (h : Valid X Y r)
    {K : Fin 15 → β → ℝ} {b₀ b₁ u v : β → ℝ} (hK : Channel K)
    (hb₀ : Distribution b₀) (hb₁ : Distribution b₁) (hδ : 0 ≤ δ)
    (hcollapse : δ ≤ 3 * Real.exp (-stem))
    (hstem : Real.log (72 / Signal X Y r) ≤ stem)
    (hu : u = contaminated δ (channelLaw (leftLaw X Y r) K) b₀)
    (hv : v = contaminated δ (channelLaw (rightLaw X Y r) K) b₁)
    (π : β → Fin 15)
    (hπp : ∀ a, marginal π u a = leftLaw X Y r a)
    (hπq : ∀ a, marginal π v a = rightLaw X Y r a)
    (m : ℕ) (test : Sample β m → ℝ) (htest : Test test) :
    (1 - Signal X Y r / 12) ^ (2 * m) / 4 ≤
        WorstError (sampleLaw u m) (sampleLaw v m) test ∧
    WorstError (sampleLaw u m) (sampleLaw v m)
      (fun w => signTest m (sampleMap signProjection m (sampleMap π m w))) ≤
      (1 - Signal X Y r / 108) ^ m / 2 := by
  constructor
  · rw [hu, hv]
    exact isolated_clade_lower h hK hb₀ hb₁ hδ hcollapse hstem m test htest
  · exact parameter_free_expanded_upper h π hπp hπq m

theorem expanded_necessary_sample_count {X Y r δ stem η : ℝ}
    (h : Valid X Y r) (hη : 0 < η)
    {K : Fin 15 → β → ℝ} {b₀ b₁ : β → ℝ} (hK : Channel K)
    (hb₀ : Distribution b₀) (hb₁ : Distribution b₁) (hδ : 0 ≤ δ)
    (hcollapse : δ ≤ 3 * Real.exp (-stem))
    (hstem : Real.log (72 / Signal X Y r) ≤ stem)
    (m : ℕ) (test : Sample β m → ℝ) (htest : Test test)
    (herr : WorstError
      (sampleLaw (contaminated δ (channelLaw (leftLaw X Y r) K) b₀) m)
      (sampleLaw (contaminated δ (channelLaw (rightLaw X Y r) K) b₁) m) test ≤ η) :
    Real.log (1 / (4 * η)) / (-2 * Real.log (1 - Signal X Y r / 12)) ≤ (m : ℝ) := by
  have hs := signal_bounds h
  have hb : 0 < 1 - Signal X Y r / 12 := by linarith
  have hb1 : 1 - Signal X Y r / 12 < 1 := by linarith
  have hden : 0 < -2 * Real.log (1 - Signal X Y r / 12) := by
    have hh := Real.log_neg hb hb1
    linarith
  have hpower : (1 - Signal X Y r / 12) ^ (2 * m) ≤ 4 * η := by
    have hh := isolated_clade_lower h hK hb₀ hb₁ hδ hcollapse hstem m test htest
    linarith
  have hlog := (Real.log_le_log_iff (pow_pos hb _) (by positivity : 0 < 4 * η)).mpr hpower
  rw [Real.log_pow] at hlog
  norm_num only [Nat.cast_mul, Nat.cast_ofNat] at hlog
  apply (div_le_iff₀ hden).mpr
  rw [Real.log_div (by norm_num) (by positivity), Real.log_one]
  nlinarith

end RootingSamples
