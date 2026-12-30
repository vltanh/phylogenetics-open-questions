module

public import SpectralRecovery.History
public import SpectralRecovery.Hybrid

@[expose] public section

noncomputable section
open scoped BigOperators
namespace SpectralRecovery

/-- `cor:jets` Distinct incident rates force a mismatch by the second derivative. -/
theorem at_most_three_rate_jump_detected {n : ℕ} (hn : n ≤ 3)
    (rates c : Fin n → ℝ) (hRates : Function.Injective rates) (hc : c ≠ 0) :
    (∑ i : Fin n, c i) ≠ 0 ∨
    (∑ i : Fin n, c i * rates i) ≠ 0 ∨
    (∑ i : Fin n, c i * rates i ^ 2) ≠ 0 := by
  by_contra h
  push Not at h
  apply hc
  apply finite_power_coefficients_unique rates c hRates
  intro j
  have hj : (j : ℕ) < 3 := lt_of_lt_of_le j.isLt hn
  have cases : (j : ℕ) = 0 ∨ (j : ℕ) = 1 ∨ (j : ℕ) = 2 := by omega
  rcases cases with h0 | h1 | h2
  · simpa [h0] using h.1
  · simpa [h1] using h.2.1
  · simpa [h2] using h.2.2

/-- `cor:assembly` Leaf-labelled restrictions identify the union of population edge geometries. -/
theorem leafwise_geometry_assembly {H E F : Type*}
    (A : E → EdgeGeometry) (B : F → EdgeGeometry)
    (a : H → E → Prop) (b : H → F → Prop)
    (hA : Function.Injective (fun e => (A e).1))
    (hB : Function.Injective (fun f => (B f).1))
    (hcoverA : ∀ e, ∃ h, a h e) (hcoverB : ∀ f, ∃ h, b h f)
    (hlocalA : ∀ h e, a h e → ∃ f, b h f ∧ A e = B f)
    (hlocalB : ∀ h f, b h f → ∃ e, a h e ∧ B f = A e) :
    (∀ e, ∃! f, A e = B f) ∧
    (∀ f, ∃! e, B f = A e) ∧
    (∀ e f, A e = B f → ∀ h, a h e ↔ b h f) := by
  have hAi : Function.Injective A := by
    intro e e' he
    exact hA (congrArg Prod.fst he)
  have hBi : Function.Injective B := by
    intro f f' hf
    exact hB (congrArg Prod.fst hf)
  constructor
  · intro e
    obtain ⟨h, hh⟩ := hcoverA e
    obtain ⟨f, _, hef⟩ := hlocalA h e hh
    refine ⟨f, hef, ?_⟩
    intro f' hef'
    exact hBi (hef'.symm.trans hef)
  constructor
  · intro f
    obtain ⟨h, hh⟩ := hcoverB f
    obtain ⟨e, _, hfe⟩ := hlocalB h f hh
    refine ⟨e, hfe, ?_⟩
    intro e' hfe'
    exact hAi (hfe'.symm.trans hfe)
  · intro e f hef h
    constructor
    · intro ha
      obtain ⟨f', hbf', hef'⟩ := hlocalA h e ha
      have hff' : f' = f := hBi (hef'.symm.trans hef)
      simpa [hff'] using hbf'
    · intro hb
      obtain ⟨e', hae', hfe'⟩ := hlocalB h f hb
      have hee' : e' = e := hAi (hfe'.symm.trans hef.symm)
      simpa [hee'] using hae'

end SpectralRecovery
