module

public import Mathlib

set_option autoImplicit false

@[expose] public section

namespace FocalFusion

open scoped BigOperators

noncomputable def dot {D : Type*} [Fintype D] (v w : D → ℝ) : ℝ :=
  ∑ j, v j * w j

abbrev Word := Fin 3 → Bool

noncomputable def parity (z : Word) : ℝ :=
  ∏ i, if z i then (-1 : ℝ) else 1

noncomputable def firstLaw (s : ℝ) (z : Word) : ℝ :=
  (1 + (4 / 5 : ℝ) * s * parity z) / 8

noncomputable def secondLaw (z : Word) : ℝ :=
  (1 / 2 : ℝ) * (if z 1 then 3 / 4 else 1 / 4) * (if z 2 then 4 / 5 else 1 / 5)

noncomputable def fusedLaw (s : ℝ) (z : Word) : ℝ :=
  8 * firstLaw s z * secondLaw z

noncomputable def nodeMarginal (law : Word → ℝ) (i : Fin 3) (a : Bool) : ℝ :=
  ∑ z : Word, if z i = a then law z else 0

noncomputable def edgeMarginal (law : Word → ℝ) (i : Fin 2) (a b : Bool) : ℝ :=
  ∑ z : Word, if z i.castSucc = a ∧ z i.succ = b then law z else 0

noncomputable def nodeUtility (law : Word → ℝ) (prediction : Word) : ℝ :=
  ∑ i, nodeMarginal law i (prediction i)

noncomputable def edgeUtility (law : Word → ℝ) (prediction : Word) : ℝ :=
  ∑ i : Fin 2, edgeMarginal law i (prediction i.castSucc) (prediction i.succ)

def UniqueBest {W : Type*} (score : W → ℝ) (target : W) : Prop :=
  ∀ z, z ≠ target → score z < score target

def plusWord : Word := fun i => decide (i.val ≠ 0)
def minusWord : Word := fun _ => true

end FocalFusion
