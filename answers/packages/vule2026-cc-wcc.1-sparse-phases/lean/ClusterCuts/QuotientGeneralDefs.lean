module

public import ClusterCuts.Defs

@[expose] public noncomputable section

namespace ClusterCuts

open Finset

def betweenBlocks {I V : Type*} (B : I → Finset V) (w : V → V → ℝ) (i j : I) : ℝ :=
  ∑ u ∈ B i, ∑ v ∈ B j, w u v

/-- The quotient threshold depends on the total number of original vertices
represented by the current group of indices. -/
def blockThreshold {I V : Type*} (B : I → Finset V) (threshold : ℕ → ℝ) (S : Finset I) : ℝ :=
  threshold (∑ i ∈ S, (B i).card)

inductive QuotientRun {I : Type*} [DecidableEq I] (w : I → I → ℝ)
    (threshold : Finset I → ℝ) : Finset I → Finset (Finset I) → Prop
  | stop (S : Finset I) (h : Robust w (threshold S) S) :
      QuotientRun w threshold S {S}
  | split (S A : Finset I) (L R : Finset (Finset I)) (side : ProperSide S A)
      (cheap : cutWeight w S A ≤ threshold S)
      (minimal : ∀ B, ProperSide S B → cutWeight w S A ≤ cutWeight w S B)
      (left : QuotientRun w threshold A L)
      (right : QuotientRun w threshold (S \ A) R) :
      QuotientRun w threshold S (L ∪ R)

def starWeight (x y : Fin 10) : ℝ :=
  if (x = 0 ∧ y ≠ 0) ∨ (x ≠ 0 ∧ y = 0) then 1 else 0

def decimalThreshold (n : ℕ) : ℝ := Real.log n / Real.log 10

end ClusterCuts
