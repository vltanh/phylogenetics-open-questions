import ClawLikelihood.Challenge

noncomputable section

namespace ClawLikelihoodSolution
open ClawLikelihoodChallenge

/-- Zero length on a chosen branch gives a separable two-coordinate objective. -/
theorem face_optimum (u : Counts) (valid : u.valid)
    (h₁ : 0 < u.pair12 + u.pair23 + u.distinct)
    (h₂ : 0 < u.pair12 + u.pair13 + u.distinct)
    (k₁ : u.pair12 + u.pair23 + u.distinct < 3 * (u.same + u.pair13))
    (k₂ : u.pair12 + u.pair13 + u.distinct < 3 * (u.same + u.pair23)) :
    let v : Fidelity :=
      ![faceEstimate (u.same + u.pair13) (u.pair12 + u.pair23 + u.distinct),
        faceEstimate (u.same + u.pair23) (u.pair12 + u.pair13 + u.distinct), 1]
    v ∈ physical ∧ ∀ w ∈ physical, w 2 = 1 → w ≠ v →
      logLikelihood u w < logLikelihood u v := by
  sorry

theorem boundary_maxima (σ : Equiv.Perm (Fin 3)) :
    localMaxOn true boundaryCounts physical (permutedPoint σ (1/8) (1/8) 1) := by
  sorry

theorem exchangeable_interior_unique (u : Counts) (valid : u.valid)
    (exchange : u.exchangeable) (v w : Fidelity)
    (hv : localMaxOn false u interior v) (hw : localMaxOn false u interior w) :
    v = w ∧ v 0 = v 1 ∧ v 1 = v 2 := by
  sorry

theorem interior_saddles (σ : Equiv.Perm (Fin 3)) :
    interiorSaddle saddleCounts (permutedPoint σ (1/10) (1/10) (1/2)) := by
  sorry

end ClawLikelihoodSolution
