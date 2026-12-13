import Mathlib

noncomputable section

namespace ClawLikelihood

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

end ClawLikelihood
