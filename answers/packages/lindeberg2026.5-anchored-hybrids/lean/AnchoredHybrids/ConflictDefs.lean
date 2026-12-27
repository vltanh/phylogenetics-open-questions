module

public import AnchoredHybrids.RawDefs

set_option autoImplicit false

@[expose] public section

namespace AnchoredHybridsDraft

open Finset Relation
open scoped Classical

variable {I X : Type*} [Fintype I] [DecidableEq I]

noncomputable def RequiredRows (A : Prescription I X) (x : X) : Finset I :=
  univ.filter fun i => A.yes i x

def ForcedMix (A : Prescription I X) (x : X) : Prop :=
  2 ≤ (RequiredRows A x).card

/-- In the global problem every data leaf is in the same group.
For block costs a group is a connected component of the required overlaps. -/
def Zone (m : X → Finset I) (perBlock : Bool) (x : X) : Set I :=
  {i | perBlock = false ∨ ∃ j ∈ m x, ReflTransGen (Overlap m) j i}

def ConflictBound (A : Prescription I X) (perBlock : Bool) (k : ℕ) : Prop :=
  (∀ i x, A.yes i x → ¬ A.no i x) ∧
    ∃ f : X → ℕ, (∀ x, ForcedMix A x → f x < k) ∧
      ∀ x y, ForcedMix A x → ForcedMix A y →
        Zone (RequiredRows A) perBlock x = Zone (RequiredRows A) perBlock y →
        (∃ i, A.yes i x ∧ A.no i y) → f x ≠ f y

end AnchoredHybridsDraft
