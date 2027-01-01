module

public import ReversibleGamma.Operators

@[expose] public noncomputable section

namespace ReversibleGamma

/-- A calibrated pair determines both its scaled distance and the normalized
negative generator, allowing unrelated choices of orthonormal bases. -/
theorem pair_identification {Ω I J : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype I] [Fintype J]
    (π : Ω → ℝ) (U : I → Ω → ℝ) (V : J → Ω → ℝ) (v : I → ℝ) (w : J → ℝ)
    (r : Rates) (d e : ℝ) (hd : 0 < d) (he : 0 < e)
    (hv : ∀ i, 0 ≤ v i) (hw : ∀ j, 0 ≤ w j)
    (hu : Modes π U) (hz : Modes π V)
    (nv : meanDiagonal π (action π U v) = 1) (nw : meanDiagonal π (action π V w) = 1)
    (obs : pairTransition π U v r d = pairTransition π V w r e) :
    d = e ∧ action π U v = action π V w := by
  sorry

/-- Any two modes with nonzero overlap have equal pair eigenvalues. -/
theorem mode_overlap {Ω I J : Type*} [Fintype Ω] [Fintype I] [Fintype J]
    (π : Ω → ℝ) (U : I → Ω → ℝ) (V : J → Ω → ℝ) (v : I → ℝ) (w : J → ℝ)
    (hu : Modes π U) (hz : Modes π V)
    (obs : action π U v = action π V w) (i : I) (j : J)
    (hn : weight π (U i) (V j) ≠ 0) : v i = w j := by
  sorry

end ReversibleGamma
