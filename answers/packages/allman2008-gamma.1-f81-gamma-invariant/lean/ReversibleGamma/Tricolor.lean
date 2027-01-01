module

public import ReversibleGamma.Partitions

@[expose] public noncomputable section

namespace ReversibleGamma

/-- A two-pair partition absent from both quartets allows inversion with three colors. -/
theorem tricolor_mixture {S : Type*} [DecidableEq S]
    (colors : Fin 3 ↪ S) (π : S → ℝ) (hp : ∀ x, 0 < π x) (v w : Part → ℝ)
    (missing : ∃ s : Split, v (displayedPart s) = w (displayedPart s))
    (eq : colorMix π v = colorMix π w) : v = w := by
  sorry

end ReversibleGamma
