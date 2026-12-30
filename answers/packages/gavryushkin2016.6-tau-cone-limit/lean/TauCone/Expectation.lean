import TauCone.Chains

set_option autoImplicit false

open MeasureTheory

namespace TauCone

/-- Ordinary integration of the pointwise four-event certificate. -/
theorem integrate_certificate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f b z : Ω → ℝ} (hf : Integrable f μ) (hb : Integrable b μ)
    (hz : Integrable z μ) (hdom : ∀ ω, f ω ≤ b ω + z ω) :
    (∫ ω, f ω ∂μ) ≤ (∫ ω, b ω ∂μ) + (∫ ω, z ω ∂μ) := by
  have h := integral_mono hf (hb.add hz) hdom
  rw [← integral_add hb hz]
  exact h

/-- Four event expectations require no independence among the events. -/
theorem four_event_expectation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {b₁ b₂ b₃ b₄ : Ω → ℝ} {a b : ℝ}
    (h₁ : Integrable b₁ μ) (h₂ : Integrable b₂ μ)
    (h₃ : Integrable b₃ μ) (h₄ : Integrable b₄ μ)
    (ha₁ : (∫ ω, b₁ ω ∂μ) ≤ a) (ha₂ : (∫ ω, b₂ ω ∂μ) ≤ a)
    (hb₃ : (∫ ω, b₃ ω ∂μ) ≤ b) (hb₄ : (∫ ω, b₄ ω ∂μ) ≤ b) :
    (∫ ω, b₁ ω + b₂ ω + b₃ ω + b₄ ω ∂μ) ≤ 2*a + 2*b := by
  have h₁₂ : Integrable (fun x => b₁ x + b₂ x) μ := h₁.add h₂
  have h₁₂₃ : Integrable (fun x => b₁ x + b₂ x + b₃ x) μ := h₁₂.add h₃
  rw [integral_add h₁₂₃ h₄, integral_add h₁₂ h₃, integral_add h₁ h₂]
  linarith

/-- Every one-coordinate first moment suffices; coordinates need not be independent. -/
theorem expected_mass {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : Ω → ℕ → ℝ) (I : Finset ℕ) (c : ℝ)
    (hi : ∀ i ∈ I, Integrable (fun ω => p ω i) μ)
    (he : ∀ i ∈ I, (∫ ω, p ω i ∂μ) = c) :
    (∫ ω, mass (p ω) I ∂μ) = (I.card:ℝ)*c := by
  unfold mass
  rw [integral_finsetSum I hi]
  calc
    (∑ i ∈ I, ∫ ω, p ω i ∂μ) = ∑ i ∈ I, c := by
      exact Finset.sum_congr rfl he
    _ = (I.card:ℝ)*c := by simp

theorem expected_failure_general {Ω α : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n k : ℕ} (A B : Ω → ℕ → Setoid α) (p q : Ω → ℕ → ℝ)
    (hk : 2 ≤ k) (hkn : 2*k ≤ n)
    (hA : ∀ ω, ChainMonotone (A ω)) (hB : ∀ ω, ChainMonotone (B ω))
    (hp : ∀ ω, Normalized n (p ω)) (hq : ∀ ω, Normalized n (q ω))
    (hfi : Integrable (fun ω => failure n (A ω) (B ω) (p ω) (q ω)) μ)
    (hbi : Integrable (fun ω => badCount n k (A ω) (B ω)) μ)
    (hzi : Integrable (fun ω => mass (p ω) (peripheral n k) +
      mass (q ω) (peripheral n k)) μ)
    (hb : (∫ ω, badCount n k (A ω) (B ω) ∂μ) ≤
      2*cherryBound n k + 2*cutBound n k) :
    (∫ ω, failure n (A ω) (B ω) (p ω) (q ω) ∂μ) ≤
      2*cherryBound n k + 2*cutBound n k +
      (∫ ω, mass (p ω) (peripheral n k) + mass (q ω) (peripheral n k) ∂μ) := by
  exact (integrate_certificate μ hfi hbi hzi
    (fun ω => failure_domination hk hkn (hA ω) (hB ω) (hp ω) (hq ω))).trans
    (add_le_add hb le_rfl)

theorem balanced_failure_bound {Ω α : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n k : ℕ} (A B : Ω → ℕ → Setoid α) (p q : Ω → ℕ → ℝ)
    (hk : 2 ≤ k) (hkn : 2*k ≤ n)
    (hA : ∀ ω, ChainMonotone (A ω)) (hB : ∀ ω, ChainMonotone (B ω))
    (hp : ∀ ω, Normalized n (p ω)) (hq : ∀ ω, Normalized n (q ω))
    (hfi : Integrable (fun ω => failure n (A ω) (B ω) (p ω) (q ω)) μ)
    (hbi : Integrable (fun ω => badCount n k (A ω) (B ω)) μ)
    (hpi : Integrable (fun ω => mass (p ω) (peripheral n k)) μ)
    (hqi : Integrable (fun ω => mass (q ω) (peripheral n k)) μ)
    (hb : (∫ ω, badCount n k (A ω) (B ω) ∂μ) ≤
      2*cherryBound n k + 2*cutBound n k)
    (hpm : (∫ ω, mass (p ω) (peripheral n k) ∂μ) =
      ((peripheral n k).card:ℝ)/((n:ℝ)-2))
    (hqm : (∫ ω, mass (q ω) (peripheral n k) ∂μ) =
      ((peripheral n k).card:ℝ)/((n:ℝ)-2)) :
    (∫ ω, failure n (A ω) (B ω) (p ω) (q ω) ∂μ) ≤ finiteBound n k := by
  have h := expected_failure_general μ A B p q hk hkn hA hB hp hq
    hfi hbi (hpi.add hqi) hb
  rw [integral_add hpi hqi, hpm, hqm, peripheral_card hk hkn] at h
  have hk3 : 3 ≤ 2*k := by omega
  have hcast : ((2*k-3:ℕ):ℝ) = 2*(k:ℝ)-3 := by
    rw [Nat.cast_sub hk3]
    push_cast
    ring
  rw [hcast] at h
  convert h using 1 <;> unfold finiteBound <;> ring

end TauCone
