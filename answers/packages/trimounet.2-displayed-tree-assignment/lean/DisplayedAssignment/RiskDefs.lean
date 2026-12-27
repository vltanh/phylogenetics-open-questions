module

public import DisplayedAssignment.GlobalDefs

open scoped Classical Topology

@[expose] public noncomputable section

namespace DisplayedAssignment

open Finset Filter Matrix

def chance {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (A : Ω → Prop) : ℝ :=
  ∑ x, if A x then p x else 0

def kept {H Ω : Type} (P : H → Ω → ℝ) (c : ℝ) (h : H) (x : Ω) : Prop :=
  ∀ e, P e x ≤ c * P h x

def affinity {Ω : Type} [Fintype Ω] (p q : Ω → ℝ) : ℝ :=
  ∑ x, Real.sqrt (p x * q x)

def columns {Ω : Type} (p : Ω → ℝ) (n : ℕ) (x : Fin n → Ω) : ℝ :=
  ∏ i, p (x i)

def decisionError {Ω : Type} [Fintype Ω] (p q : Ω → ℝ) (d : Ω → Bool) : ℝ :=
  ∑ x, if d x then p x else q x

end DisplayedAssignment
