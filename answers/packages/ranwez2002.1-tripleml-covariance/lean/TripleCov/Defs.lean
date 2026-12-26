import Mathlib

open scoped BigOperators

namespace TripleCov

noncomputable def weightedMean {X ι : Type*} [Fintype X]
    (p : X → ℝ) (value : X → ι → ℝ) : ι → ℝ :=
  fun i => ∑ x, p x * value x i

noncomputable def meanScore {X ι : Type*} [Fintype X]
    (s : X → (ι → ℝ) → (ι → ℝ)) (q : X → ℝ) (θ : ι → ℝ) : ι → ℝ :=
  weightedMean q (fun x => s x θ)

noncomputable def forwardRhs {X G : Type*} (K : G → Type*)
    [Fintype G] [∀ g, Fintype (K g)] [LinearOrder G]
    (B : (g h : G) → Matrix (K g) (K h) ℝ)
    (s φ : X → (g : G) → K g → ℝ) (x : X) (g : G) : K g → ℝ :=
  fun i => s x g i + ∑ h, if h < g then (B g h).mulVec (φ x h) i else 0

noncomputable def weightedCov {X ι : Type*} [Fintype X]
    (p : X → ℝ) (value : X → ι → ℝ) : Matrix ι ι ℝ :=
  fun i j =>
    ∑ x, p x * (value x i - weightedMean p value i) *
      (value x j - weightedMean p value j)

noncomputable def quad {ι : Type*} [Fintype ι]
    (V : Matrix ι ι ℝ) (z : ι → ℝ) : ℝ :=
  ∑ i, z i * V.mulVec z i

def posDef {ι : Type*} [Fintype ι] (V : Matrix ι ι ℝ) : Prop :=
  V.transpose = V ∧ ∀ z : ι → ℝ, z ≠ 0 → 0 < quad V z

def ones {ι : Type*} : ι → ℝ := fun _ => 1

noncomputable def positiveWeight (Vinv : Matrix (Fin 2) (Fin 2) ℝ) : Fin 2 → ℝ :=
  fun i => (Vinv.mulVec ones) i / (∑ j, (Vinv.mulVec ones) j)

end TripleCov
