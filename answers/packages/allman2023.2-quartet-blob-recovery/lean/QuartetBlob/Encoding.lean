module

public import QuartetBlob.Binary
public import QuartetBlob.Label

set_option autoImplicit false

@[expose] public section

namespace QuartetBlobProof

open QuartetBlob

variable {n : ℕ}

variable {X : Type} [NeZero n] {q : Oracle X} {index : Gap n ≃ X} {P : Entry}

omit [NeZero n] in
lemma tree_equivalence : TreeLayout q index P ↔ Layout q index P := by
  constructor
  · rintro ⟨p,h⟩
    refine ⟨p,?_⟩
    intro a b c d s
    rw [←h _ _ _ _ s]
    exact exists_congr (fun w => (quartet_by_cuts p w a b c d).symm)
  rintro ⟨p,h⟩
  refine ⟨p,?_⟩
  intro a b c d s
  rw [←h _ _ _ _ s]
  exact exists_congr (fun w => quartet_by_cuts p w a b c d)

theorem tree_reconstruction (hn : 4 ≤ n) (q : Oracle X) (index : Gap n ≃ X) :
    ((∃ P, recover (Numbered q index) = some P) ↔ ∃ P, TreeLayout q index P) ∧
    (∀ P, recover (Numbered q index) = some P →
      TreeLayout q index P ∧ Compatible q index ∧
      ∀ R, TreeLayout q index R → (hybrids P.1).card ≤ (hybrids R.1).card) := by
  constructor
  · rw [labeled_recovery hn]
    exact exists_congr (fun _ => tree_equivalence.symm)
  intro P h
  obtain ⟨hp,best⟩ := minimum_hybrids hn h
  exact ⟨tree_equivalence.mpr hp,labeled_order hp,fun R r => best R (tree_equivalence.mp r)⟩

theorem tree_order (p : TreeLayout q index P) : Compatible q index := by
  exact labeled_order (tree_equivalence.mp p)

end QuartetBlobProof
