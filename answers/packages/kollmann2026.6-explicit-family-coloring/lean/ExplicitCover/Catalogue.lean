module

public import ExplicitCover.RawSequence

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open Finset Relation

namespace Raw
namespace Network
noncomputable section
open scoped Classical

variable {N : Network} {S : List Pair}

lemma words_iff {X : Finset ℕ} {k : ℕ} :
    S ∈ words X k ↔ S.length ≤ k ∧ ∀ p ∈ S, p.1 ∈ X ∧ p.2 ∈ X := by
  induction k generalizing S with
  | zero => simp [words]; grind
  | succ k ih =>
    cases S with
    | nil => simp [words]
    | cons p S =>
      simp [words,ih]
      constructor
      · rintro ⟨a,ha,b,hb,⟨hl,hs⟩,rfl⟩; exact ⟨hl,⟨ha,hb⟩,hs⟩
      rintro ⟨hl,⟨ha,hb⟩,hs⟩
      exact ⟨_,ha,_,hb,⟨hl,hs⟩,rfl⟩

lemma mem_candidates {tc : Bool} : S ∈ N.candidates tc ↔ N.SequenceOK tc S := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_,h⟩⟩
  refine words_iff.mpr ⟨?_,fun p hp => (h.1.1.1 p hp).2⟩
  have := effective_len h.1.2.1
  omega

end
end Network
end Raw

end ExplicitCover
