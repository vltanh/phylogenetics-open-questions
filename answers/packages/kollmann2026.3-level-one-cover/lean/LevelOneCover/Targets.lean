module

public import LevelOneCover.Gall

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Relation

noncomputable section

open scoped Classical

open Network

variable {B H T U : Network} {x y z : ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

variable {N M : Network}

lemma level_row (h : LevelOne N) : ∃ S, MinimalReduction N S ∧ TreeChildSequence S := by
  apply level_induction h
  · intro N h a
    rcases a.cases h with t|⟨_,g⟩
    · obtain ⟨S,m,_⟩ := t.row 0
      exact ⟨_,m,t.tc m⟩
    exact g.row
  · intro B H l b k _ _ ih ik
    obtain ⟨O,o,t⟩ := ih
    obtain ⟨I,i,u⟩ := ik
    exact ⟨_,((compose H.root k.1 i o).full b.1 k.1 l).1,assemble_tc l k.1 i o u t⟩

end
end LevelOneCover
