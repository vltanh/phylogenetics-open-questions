module

public import ReversibleGamma.Calibration

@[expose] public noncomputable section

namespace ReversibleGamma

/-- A single pair with positive distance gives a common ordered spectral basis.
The unknown rate list in the first basis represents the second generator and
each of its spectral functions, including transitions on every edge. -/
theorem common_modes {Ω I J : Type*} [Fintype Ω] [Fintype I] [Fintype J]
    (π : Ω → ℝ) (U : I → Ω → ℝ) (V : J → Ω → ℝ) (v : I → ℝ) (w : J → ℝ)
    (r s : Rates) (d e : ℝ) (hd : 0 < d) (he : 0 < e)
    (hv : ∀ i, 0 ≤ v i) (hw : ∀ j, 0 ≤ w j)
    (hu : Modes π U) (hz : Modes π V)
    (obs : pairTransition π U v r d = pairTransition π V w s e) :
    ∃ z : I → ℝ, (∀ i, ∃ j, z i = w j) ∧ (∀ j, ∃ i, z i = w j) ∧
      (∀ i k, v i < v k ↔ z i < z k) ∧
      (∀ h : ℝ → ℝ, action π U (h ∘ z) = action π V (h ∘ w)) ∧
      (∀ i, survival r.p r.shape (d * v i) = survival s.p s.shape (e * z i)) := by
  sorry

end ReversibleGamma
