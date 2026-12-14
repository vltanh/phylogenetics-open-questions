module
public import DominantTaxa.Exchange
@[expose] public noncomputable section
namespace DominantTaxa
open Finset Relation
open scoped Classical
variable {X Y V W B C D : Nodes} {a b c u v w x y z r s k : ℕ} {E F G : Arcs}
  {L : ℕ → ℕ} {P : Table} {H : ℕ → Prop}

variable {d : ℕ}

theorem quotient_sdiff (l : C ⊆ D) (p : c ∈ C) :
    quotientSet X C c \ quotientSet D C c = X \ D := by
  ext a
  simp only [quotientSet,mem_sdiff,mem_insert]
  have h : a ∈ C → a ∈ D := fun i => l i
  have j := l p
  grind

theorem nested_rep (l : C ⊆ D) (p : Represents P X C c) (q : Represents P X D d) :
    Represents P X D (replaceLabel C c d) := by
  by_cases h : d ∈ C
  · rw [replace_inside h]
    refine ⟨l p.1,?_⟩
    intro a i u j v k
    have y {x} (b : x ∈ X \ D) : x ∈ X \ C :=
      mem_sdiff.mpr ⟨(mem_sdiff.mp b).1,fun t => (mem_sdiff.mp b).2 (l t)⟩
    have m := p.2 _ h _ (y j) _ (y k)
    have z := q.2 a i u j v k
    exact ⟨m.1 ∘ z.1,m.2 ∘ z.2⟩
  rwa [show replaceLabel C c d = d by simp [replaceLabel,h]]

theorem nested_split (l : C ⊆ D) (p : Represents P X C c) (v : SN P X D)
    (q : Represents P X D d) :
    SN P (quotientSet X C c) (quotientSet D C c) ∧
    Represents P (quotientSet X C c) (quotientSet D C c) (replaceLabel C c d) ∧
    quotientSet (quotientSet X C c) (quotientSet D C c) (replaceLabel C c d) =
      quotientSet X D (replaceLabel C c d) := by
  have sub := quotient_sub l p.1
  have m : replaceLabel C c d ∈ quotientSet D C c := by
    by_cases i : d ∈ C
    · rw [replace_inside i]
      exact mem_insert_self _ _
    have g : d ∈ D \ C := mem_sdiff.mpr ⟨q.1,i⟩
    rw [replace_out g]
    exact mem_insert_of_mem g
  have r := nested_rep l p q
  refine ⟨⟨⟨_,m⟩,?_,?_⟩,⟨m,?_⟩,?_⟩
  · intro i j
    rcases mem_insert.mp j with rfl|k
    · exact mem_insert_self _ _
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨v.2.1 (mem_sdiff.mp k).1,(mem_sdiff.mp k).2⟩)
  · intro a i b j x k
    rw [quotient_sdiff l p.1] at k
    exact v.2.2 _ (sub i) _ (sub j) _ k
  · intro a i b j x k
    rw [quotient_sdiff l p.1] at j k
    exact r.2 _ (sub i) _ j _ k
  exact congrArg (insert (replaceLabel C c d)) (quotient_sdiff l p.1)

theorem disjoint_quotient (l : Disjoint C D) (v : C ⊆ X) (d : ℕ) :
    C ⊆ quotientSet X D d :=
  fun _ i => mem_insert_of_mem (mem_sdiff.mpr ⟨v i,disjoint_left.mp l i⟩)

theorem disjoint_switch (l : Disjoint C D) (p : c ∈ C) (q : d ∈ D) :
    quotientSet (quotientSet X C c) D d = quotientSet (quotientSet X D d) C c := by
  ext a
  have y := disjoint_left.mp l p
  have z := disjoint_left.mp l.symm q
  simp only [quotientSet,mem_insert,mem_sdiff]
  grind

end DominantTaxa
