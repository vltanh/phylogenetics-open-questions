import Mathlib

open scoped BigOperators

namespace PathTriplet

noncomputable def pathDistance (g a : ℕ → ℝ) (i j : ℕ) : ℝ :=
  a i + (∑ k ∈ Finset.Ico i j, g k) + a j

noncomputable def shortContrast (m : ℕ) (d : ℕ → ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.range m, d i (i + 2)) -
    (∑ i ∈ Finset.range (m - 1), d (i + 1) (i + 2))

structure Limbs where
  left : ℝ
  center : ℝ
  right : ℝ

noncomputable def limbs (d12 d23 d13 : ℝ) : Limbs :=
  ⟨(d12 + d13 - d23) / 2, (d12 + d23 - d13) / 2, (d23 + d13 - d12) / 2⟩

def spin (s : Bool) : ℝ := if s then 1 else -1

noncomputable def classProb (c12 c23 c13 : ℝ) (s t : Bool) : ℝ :=
  (1 + spin s * c12 + spin t * c23 + spin s * spin t * c13) / 4

noncomputable def tripletLaw (p : Limbs) : Bool → Bool → ℝ :=
  classProb (Real.exp (-(p.left + p.center))) (Real.exp (-(p.center + p.right)))
    (Real.exp (-(p.left + p.right)))

noncomputable def moment (f h : Bool → Bool → ℝ) : ℝ :=
  ∑ s, ∑ t, f s t * h s t

noncomputable def classLogLik (frequency law : Bool → Bool → ℝ) : ℝ :=
  moment frequency (fun s t => Real.log (law s t))

noncomputable def binaryLaw (a : ℝ) (s : Bool) : ℝ := (1 + spin s * a) / 2

noncomputable def binaryKL (a b : ℝ) : ℝ :=
  ∑ s : Bool, binaryLaw a s * Real.log (binaryLaw a s / binaryLaw b s)

noncomputable def gapKLBound (L Δ : ℝ) : ℝ :=
  (1 - Real.exp (-Δ)) ^ 2 / (Real.exp (2 * L) - Real.exp (-2 * Δ))

end PathTriplet
