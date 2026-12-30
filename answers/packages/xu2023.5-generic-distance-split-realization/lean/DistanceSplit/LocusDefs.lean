module

public import DistanceSplit.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Algebra.MvPolynomial

@[expose] public section

namespace DistanceSplit

open MeasureTheory

noncomputable section

def specialize {H E : Type*} (l : E → ℝ) :
    MvPolynomial (H ⊕ E) ℝ →+* MvPolynomial H ℝ :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (Sum.elim MvPolynomial.X (fun e => MvPolynomial.C (l e)))

def Regular {α : Type*} [Fintype α] (p : MvPolynomial α ℝ) : Prop :=
  (∀ᵐ x : α → ℝ, MvPolynomial.eval x p ≠ 0) ∧
  Dense {x : α → ℝ | MvPolynomial.eval x p ≠ 0}

def Resolved (S : Fin 3 → ℝ) (i : Fin 3) : Prop :=
  ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ FourPointAt S i j k

def Mixed {T : Type*} (q : T → Fin 3) : Prop := ∃ s t, q s ≠ q t

def Agreement {H E : Type*} [Fintype H] [DecidableEq H] [Fintype E]
    (g : H → ℝ) (l : E → ℝ)
    (p t : (H → Bool) → E → ℝ) (q : (H → Bool) → Fin 3) : Prop :=
  ∀ i, Resolved (meanPair (switchingWeight g) (pathLength p l) (pathLength t l) q) i ↔
    ∀ s, q s = i

end

end DistanceSplit
