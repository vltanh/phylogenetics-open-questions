module

public import FoldingGap.Conflict

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

variable {S V : Type} [Fintype V] {N : Graph V S} {R : S → S → S → Prop}

theorem level_one_test (ok : Multi N) (req : RealizesConflicts N R)
    (dense : Spans R) (few : level N ≤ 1) : ExactOne R := by
  obtain ⟨j,only⟩ := ok.pole few
  let X := fun a => if Reach N j (N.leaf a) then (1 : ℕ) else 0
  refine ⟨X,fun a => by unfold X; split <;> decide,?_⟩
  intro a b c p
  have locks (r : V) (U : V → Prop) (zone : Region N r U) :
      (U (N.leaf a) ∧ U (N.leaf b) ∨ U (N.leaf b) ∧ U (N.leaf c)) →
        ∀ x, U (N.leaf x) := by
    have closed : ClosedOn R (fun x => U (N.leaf x)) :=
      fun x y z h => zone.implications ok (req _ _ _ h).1 (req _ _ _ h).2
    exact dense _ closed _ _ _ p
  have l : Locked N a b := fun r U zone x y => locks r U zone (.inl ⟨x,y⟩)
  have m : Locked N b c := fun r U zone y z => locks r U zone (.inr ⟨y,z⟩)
  rcases ok.conflict only l m (req _ _ _ p).1 (req _ _ _ p).2
    with ⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩ <;> simp [X,x,y,z]

end FoldingGap
