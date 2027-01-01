module

public import CriticalCensus.Damping
public import CriticalCensus.LocalTaylor

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

def controlled {d : ℕ} (L : Frame d) (s : ℝ) (Q : Fin (d+1) → Block d)
    (c A : ℝ) : Prop :=
  ∀ i t, inDomain s t → ‖phi L s (Q i) t‖ ≤ Real.exp (-(c * ‖t‖^2)) ∧
    c * ‖t‖^2 ≤ rateForm L s (Q i) t ∧ rateForm L s (Q i) t ≤ A * ‖t‖^2 ∧
    ‖phi L s (Q i) t - (Real.exp (-rateForm L s (Q i) t) : ℂ)‖ ≤ A * ‖t‖^3

theorem uniform_control {d : ℕ} {S : Set (Fin d → ℤ)} {L : Frame d} {s : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hl : latticeFrame S L) (hz : 0 ∈ S)
    {Q : Fin (d+1) → Block d} (hQ : ∀ i, ∀ v ∈ S, ∃ y ∈ (Q i).support, v = projected y) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ controlled L s Q c A := by
  sorry

end CriticalCensus
