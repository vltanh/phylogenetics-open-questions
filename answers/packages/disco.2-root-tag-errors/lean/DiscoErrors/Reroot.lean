module

public import DiscoErrors.Path

@[expose] public noncomputable section

namespace DiscoErrors

/-- On every root edge the final active tree has the full species support. -/
theorem finalCover {A B : Type*} [DecidableEq A]
    (species : B → A) (T : Tree A) (G H : Tree B)
    (unique : (leaves T).Nodup) (gene : NoLoss species T G)
    (rooting : Relation.ReflTransGen RootStep G H) :
    speciesSet species (process species H).1 = speciesSet id T := by
  obtain ⟨u,h,b⟩ := (positioned unique gene rooting).complete
  exact b.active.trans h.covers

/-- Every emitted tree is a single-copy restriction at any root edge. -/
theorem noLossRooting {A B : Type*} [DecidableEq A]
    (species : B → A) (T : Tree A) (G H : Tree B)
    (unique : (leaves T).Nodup) (gene : NoLoss species T G)
    (rooting : Relation.ReflTransGen RootStep G H) :
    (∃ out ∈ outputs species H, speciesSet species out = speciesSet id T) ∧
    ∀ out ∈ outputs species H,
      ((leaves out).map species).Nodup ∧ speciesSet species out ⊆ speciesSet id T ∧
      ∀ a b c d : A, [a,b,c,d].Nodup →
        a ∈ speciesSet species out → b ∈ speciesSet species out →
        c ∈ speciesSet species out → d ∈ speciesSet species out →
        (displays (mapTree species out) a b c d ↔ displays T a b c d) := by
  obtain ⟨u,h,b⟩ := (positioned unique gene rooting).complete
  constructor
  · exact ⟨_,List.mem_cons_self, b.active.trans h.covers⟩
  · intro out ho
    have g : Good T (mapTree species out) := by
      rcases List.mem_cons.mp ho with rfl | d
      · exact h.toGood.order b.shape
      · exact b.done _ d
    refine ⟨by simpa using g.nd, by simpa using g.sub, ?_⟩
    intro a c d e _
    simpa using g.correct a c d e

end DiscoErrors
