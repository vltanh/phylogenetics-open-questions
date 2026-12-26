import Mathlib

open scoped BigOperators

namespace QuantaOverheadsDraft

def total {U : Type*} [Fintype U] (m : U → ℚ) : ℚ :=
  ∑ u, m u

noncomputable def pairMass {U : Type*} [Fintype U] [DecidableEq U] (m : U → ℚ) : ℚ :=
  (∑ u, ∑ v, if u = v then 0 else m u * m v) / 2

def coMass {U : Type*} [Fintype U] (m : U → ℚ) (u : U) : ℚ :=
  m u * (total m - m u)

def excluding {U : Type*} [DecidableEq U] (m : U → ℚ) (u v : U) : U → ℚ :=
  fun w => if w = u ∨ w = v then 0 else m w

noncomputable def projectSum {I O : Type*} [Fintype I] [DecidableEq O]
    (collapse : I → Option O) (w : I → ℚ) (target : O) : ℚ :=
  ∑ i, if collapse i = some target then w i else 0

noncomputable def supportCount {I O : Type*} [Fintype I] [DecidableEq O]
    (collapse : I → Option O) (w : I → ℚ) (target : O) : ℕ :=
  (Finset.univ.filter (fun i => collapse i = some target ∧ 0 < w i)).card

noncomputable def projectMean {I O : Type*} [Fintype I] [DecidableEq O]
    (collapse : I → Option O) (w : I → ℚ) (target : O) : ℚ :=
  (∑ i, if collapse i = some target ∧ 0 < w i then w i else 0) /
    (supportCount collapse w target : ℚ)

def pairCollapse : Fin 2 → Option Unit := fun _ => some ()

def feasibleProduct {I : Type*} {X : I → Type*} (valid : ∀ i, X i → Prop)
    (a : ∀ i, X i) : Prop :=
  ∀ i, valid i (a i)

def summedEnergy {I : Type*} [Fintype I] {X : I → Type*} (scale : I → ℚ)
    (energy : ∀ i, X i → ℚ) (a : ∀ i, X i) : ℚ :=
  ∑ i, scale i * energy i (a i)

def expandedEnergy {I : Type*} [Fintype I] (coefficient : I → ℚ) (term : I → ℚ) : ℚ :=
  ∑ i, coefficient i * term i

def ceilDouble (weight capacity : ℕ) : ℕ :=
  (2 * weight + capacity - 1) / capacity

end QuantaOverheadsDraft
