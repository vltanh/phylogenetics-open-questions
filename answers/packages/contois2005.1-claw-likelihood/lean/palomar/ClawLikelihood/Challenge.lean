import Mathlib

noncomputable section

namespace ClawLikelihoodChallenge

abbrev Fidelity := Fin 3 → ℝ

structure Counts where
  same : ℝ
  pair12 : ℝ
  pair13 : ℝ
  pair23 : ℝ
  distinct : ℝ

def Counts.valid (u : Counts) : Prop :=
  0 ≤ u.same ∧ 0 ≤ u.pair12 ∧ 0 ≤ u.pair13 ∧ 0 ≤ u.pair23 ∧
  0 ≤ u.distinct ∧ 0 < u.same + u.pair12 + u.pair13 + u.pair23 + u.distinct

def Counts.exchangeable (u : Counts) : Prop := u.pair12 = u.pair13 ∧ u.pair13 = u.pair23

def probabilities (v : Fidelity) : Fin 5 → ℝ :=
  let x := v 0
  let y := v 1
  let z := v 2
  let s := x*y + x*z + y*z
  let w := x*y*z
  ![(1+3*s+6*w)/64, (1-s-2*w+4*x*y)/64, (1-s-2*w+4*x*z)/64,
    (1-s-2*w+4*y*z)/64, (1-s+2*w)/64]

def logLikelihood (u : Counts) (v : Fidelity) : ℝ :=
  u.same * Real.log (probabilities v 0) + u.pair12 * Real.log (probabilities v 1) +
  u.pair13 * Real.log (probabilities v 2) + u.pair23 * Real.log (probabilities v 3) +
  u.distinct * Real.log (probabilities v 4)

def physical : Set Fidelity :=
  {v | (∀ i, 0 < v i ∧ v i ≤ 1) ∧ ∀ j, 0 < probabilities v j}

def interior : Set Fidelity :=
  {v | (∀ i, 0 < v i ∧ v i < 1) ∧ ∀ j, 0 < probabilities v j}

def localMaxOn (strict : Bool) (u : Counts) (domain : Set Fidelity) (v : Fidelity) : Prop :=
  v ∈ domain ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ w ∈ domain, w ≠ v → dist w v < ε →
      if strict then logLikelihood u w < logLikelihood u v
      else logLikelihood u w ≤ logLikelihood u v

def stationary (u : Counts) (v : Fidelity) : Prop :=
  ∀ i : Fin 3, HasDerivAt (fun t : ℝ => logLikelihood u (Function.update v i t)) 0 (v i)

def interiorSaddle (u : Counts) (v : Fidelity) : Prop :=
  v ∈ interior ∧ stationary u v ∧
    ∀ ε : ℝ, 0 < ε →
      (∃ w ∈ interior, dist w v < ε ∧ logLikelihood u w < logLikelihood u v) ∧
      (∃ w ∈ interior, dist w v < ε ∧ logLikelihood u v < logLikelihood u w)

def permutedPoint (σ : Equiv.Perm (Fin 3)) (x y z : ℝ) : Fidelity :=
  fun i => (![x, y, z] : Fidelity) (σ i)

def boundaryCounts : Counts := ⟨1, 10, 10, 10, 1⟩

def saddleCounts : Counts := ⟨34, 207, 207, 207, 180⟩

def faceEstimate («matches» mismatches : ℝ) : ℝ :=
  (3 * «matches» - mismatches) / (3 * («matches» + mismatches))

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

end ClawLikelihoodChallenge
