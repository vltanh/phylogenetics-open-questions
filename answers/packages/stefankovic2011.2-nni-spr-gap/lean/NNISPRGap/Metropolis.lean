module

public import NNISPRGap.Acceptance
public import NNISPRGap.Rejection
public import NNISPRGap.Average
public import NNISPRGap.Drift

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

/-- **Theorem B** (`ext:metropolis`). Quartic mixing bound for the single-proposal regrafting chain. -/
theorem metropolis_mixes {Ω : Type} [Fintype Ω] [DecidableEq Ω] {n D : ℕ}
    {w : Distribution Ω} {k : Finset Ω → ℝ} {z : Ω} {g : ℝ}
    (hn : 0 < n) (hD : 0 < D) (hw : ∀ x, 0 < w x)
    (hk : blocks n k) (hg : 256 * (n:ℝ)^2 ≤ g)
    (hi : improves w z k g) (hr : ∀ x, potential w z x ≤ D * (n:ℝ)^2 * g) :
    stochastic (metropolis w (proposal k)) ∧
    stationary (metropolis w (proposal k)) (normalized w) ∧
    ∀ x, tv (run (metropolis w (proposal k)) x (128*D*n^4)) (normalized w) ≤ 1/8 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp : 0 < g := lt_of_lt_of_le (by positivity) hg
  obtain ⟨hq,hsym,_⟩ := uniform_proposal hn hk
  obtain ⟨hP,hs⟩ := metropolis_stationary hw hq hsym
  obtain ⟨hV,_⟩ := log_drift hn hw hk hp hi
  have hd := metropolis_drift hn hw hk hp hi
  refine ⟨hP,hs,?_⟩
  intro x
  apply average_mixes hP (normalized_pmf hw z) hs (fun y => ⟨hV y,hr y⟩)
    (by positivity : 0 < g / (8*n^2)) hd _ (by positivity) _ x
  push_cast
  have hd' : 0 < (D:ℝ) := by exact_mod_cast hD
  field_simp
  nlinarith


end NNISPRGap
