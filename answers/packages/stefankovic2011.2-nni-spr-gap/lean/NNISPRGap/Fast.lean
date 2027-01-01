module

public import NNISPRGap.Bath
public import NNISPRGap.Average
public import NNISPRGap.Drift

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

/-- **Lemma 13** (`lem:fast`). Cubic mixing bound for the regrafting heat bath. -/
theorem fast {Ω : Type} [Fintype Ω] [DecidableEq Ω] {n D : ℕ}
    {w : Distribution Ω} {k : Finset Ω → ℝ} {z : Ω} {g : ℝ}
    (hn : 0 < n) (hD : 0 < D) (hw : ∀ x, 0 < w x)
    (hk : blocks n k) (hg : 256 * (n:ℝ)^2 ≤ g)
    (hi : improves w z k g) (hr : ∀ x, potential w z x ≤ D * (n:ℝ)^2 * g) :
    stochastic (heat w k) ∧ stationary (heat w k) (normalized w) ∧
    ∀ x, tv (run (heat w k) x (64*D*n^3)) (normalized w) ≤ 1/8 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp : 0 < g := lt_of_lt_of_le (by positivity) hg
  obtain ⟨hP, hs⟩ := heat_chain hw hk
  obtain ⟨hV, hd⟩ := log_drift hn hw hk hp hi
  refine ⟨hP,hs,?_⟩
  intro x
  apply average_mixes hP (normalized_pmf hw z) hs (fun y => ⟨hV y,hr y⟩)
    (by positivity : 0 < g / (4*n)) hd _ (by positivity) _ x
  push_cast
  have hd' : 0 < (D:ℝ) := by exact_mod_cast hD
  field_simp
  nlinarith


end NNISPRGap
