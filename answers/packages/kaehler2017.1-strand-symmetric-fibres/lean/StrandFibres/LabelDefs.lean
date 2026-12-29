module

public import StrandFibres.TreeDefs

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StrandFibres

variable {ι X : Type*} [Fintype ι]

/-- Conditional on state i at C, give the probability of j at D. -/
def link (T : Process X ι) (C D : Set X) : Table ι :=
  if D ⊆ C then T.path C D else
    fun i j => marginal T D j * T.path D C j i / marginal T C i

/-- A comparable clade may order another clade's rows once its own labels are fixed. -/
inductive Anchored (T : Process X ι) (probe : Set X → Set X → Prop)
    (classOf : Set X → Set X → Table ι → Prop) : Set X → Prop
  | tip (x : X) : Anchored T probe classOf {x}
  | pass {C D : Set X} (hc : Node T.shape C) (hd : Node T.shape D)
      (cmp : D ⊆ C ∨ C ⊆ D) (used : probe C D) (good : classOf C D (link T C D))
      (tail : Anchored T probe classOf D) : Anchored T probe classOf C

structure Ordered (T : Process X ι) (probe : Set X → Set X → Prop)
    (classOf : Set X → Set X → Table ι → Prop) : Prop where
  reaches : ∀ C, Node T.shape C → Anchored T probe classOf C
  compatible : ∀ C D, Node T.shape C → Node T.shape D → probe C D →
    ∀ σ : Equiv.Perm ι, classOf C D (fun i => link T C D (σ i)) → σ = Equiv.refl ι

def Identical (T U : Process X ι) : Prop :=
  SameTopology T U ∧ T.prior = U.prior ∧
    ∀ C D, Node T.shape C → Node T.shape D → D ⊆ C → T.path C D = U.path C D

def DiagonallyLargest (A : Table ι) : Prop := ∀ j i, i ≠ j → A i j < A j j

end StrandFibres
