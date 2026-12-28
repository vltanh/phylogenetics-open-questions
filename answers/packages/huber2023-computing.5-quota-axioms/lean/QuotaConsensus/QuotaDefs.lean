module

public import QuotaConsensus.Voting

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace QuotaConsensus

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]


def DistinctTest (W : Families ι) : Prop :=
  ∀ P : Profile (Fin 3 ⊕ ι) ι, Ballots P → Function.Injective P → Compatible (elect W P)

def Unweighted (p q : ℝ) (ι : Type*) [Fintype ι] : Families ι :=
  fun b A => (if b then q else p) * Fintype.card ι < A.card

def DistinctUniversal (p q : ℝ) : Prop := ∀ m : ℕ, 0 < m → DistinctTest (Unweighted p q (Fin m))

def Normalized (w : ι → ℝ) : Prop := (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

def Weighted (p q : ℝ) (w : ι → ℝ) : Families ι :=
  fun b A => (if b then q else p) < ∑ i ∈ A, w i

def RealUniversal (p q : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (m : ℕ) (P : Profile α (Fin m)) (w : Fin m → ℝ),
    Normalized w → Ballots P → Compatible (elect (Weighted p q w) P)

end QuotaConsensus
