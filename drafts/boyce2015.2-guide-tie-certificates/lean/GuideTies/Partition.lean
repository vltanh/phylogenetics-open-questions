import GuideTies.Defs

namespace GuideTies

@[simp] lemma mem_join (P : Partition) (A B X : Block) :
    X ∈ join P A B ↔ X = A ∪ B ∨ X ∈ P ∧ X ≠ A ∧ X ≠ B := by
  simp only [join, Finset.mem_insert, Finset.mem_erase]
  tauto

lemma joined_mem (P : Partition) (A B : Block) : A ∪ B ∈ join P A B := by
  simp

lemma retained_mem (P : Partition) (A B C : Block)
    (hC : C ∈ P) (hCA : C ≠ A) (hCB : C ≠ B) : C ∈ join P A B := by
  exact (mem_join _ _ _ _).2 (Or.inr ⟨hC, hCA, hCB⟩)

lemma equal_of_overlap {P : Partition} (hP : WellFormed P)
    {A B : Block} (hA : A ∈ P) (hB : B ∈ P)
    {x : ℕ} (hxA : x ∈ A) (hxB : x ∈ B) : A = B := by
  by_contra h
  exact Finset.disjoint_left.mp (hP.2 A hA B hB h) hxA hxB

lemma union_not_mem {P : Partition} (hP : WellFormed P)
    {A B : Block} (hA : A ∈ P) (hB : B ∈ P) (hAB : A ≠ B) : A ∪ B ∉ P := by
  intro hU
  obtain ⟨a, ha⟩ := hP.1 A hA
  obtain ⟨b, hb⟩ := hP.1 B hB
  have hUA : A ∪ B = A := equal_of_overlap hP hU hA (Finset.mem_union_left B ha) ha
  have hUB : A ∪ B = B := equal_of_overlap hP hU hB (Finset.mem_union_right A hb) hb
  exact hAB (hUA.symm.trans hUB)

lemma join_wellFormed {P : Partition} (hP : WellFormed P)
    {A B : Block} (hA : A ∈ P) (hB : B ∈ P) (hAB : A ≠ B) :
    WellFormed (join P A B) := by
  constructor
  · intro X hX
    rcases (mem_join _ _ _ _).1 hX with rfl | ⟨hX, _, _⟩
    · exact (hP.1 A hA).mono Finset.subset_union_left
    · exact hP.1 X hX
  · intro X hX Y hY hXY
    rcases (mem_join _ _ _ _).1 hX with rfl | ⟨hX, hXA, hXB⟩
    · rcases (mem_join _ _ _ _).1 hY with hYU | ⟨hY, hYA, hYB⟩
      · exact False.elim (hXY hYU.symm)
      · exact Finset.disjoint_union_left.mpr
          ⟨hP.2 A hA Y hY hYA.symm, hP.2 B hB Y hY hYB.symm⟩
    · rcases (mem_join _ _ _ _).1 hY with rfl | ⟨hY, _, _⟩
      · exact Finset.disjoint_union_right.mpr
          ⟨hP.2 X hX A hA hXA, hP.2 X hX B hB hXB⟩
      · exact hP.2 X hX Y hY hXY

lemma join_card {P : Partition} (hP : WellFormed P)
    {A B : Block} (hA : A ∈ P) (hB : B ∈ P) (hAB : A ≠ B) :
    (join P A B).card + 1 = P.card := by
  have hB' : B ∈ P.erase A := Finset.mem_erase.mpr ⟨hAB.symm, hB⟩
  have hU : A ∪ B ∉ (P.erase A).erase B := by
    intro hu
    exact union_not_mem hP hA hB hAB
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))
  have h1 := Finset.card_erase_add_one hA
  have h2 := Finset.card_erase_add_one hB'
  rw [join, Finset.card_insert_of_not_mem hU]
  omega

lemma join_swap (P : Partition) (A B : Block) : join P A B = join P B A := by
  ext X
  simp only [mem_join, Finset.union_comm]
  tauto

/-- Raw merge expressions commute.  Legality of the residual events is proved
separately in `strict_diamond`; it requires disjoint operands. -/
theorem join_commute {P : Partition} (hP : WellFormed P)
    {A B C D : Block} (hA : A ∈ P) (hB : B ∈ P)
    (hC : C ∈ P) (hD : D ∈ P) (hAB : A ≠ B) (hCD : C ≠ D) :
    join (join P A B) C D = join (join P C D) A B := by
  have hU : A ∪ B ∉ P := union_not_mem hP hA hB hAB
  have hV : C ∪ D ∉ P := union_not_mem hP hC hD hCD
  have hUC : A ∪ B ≠ C := fun h => hU (h.symm ▸ hC)
  have hUD : A ∪ B ≠ D := fun h => hU (h.symm ▸ hD)
  have hVA : C ∪ D ≠ A := fun h => hV (h.symm ▸ hA)
  have hVB : C ∪ D ≠ B := fun h => hV (h.symm ▸ hB)
  ext X
  simp only [mem_join]
  aesop

/-- Two overlapping two-block unions are permanently incompatible. -/
lemma union_collision {P : Partition} (hP : WellFormed P)
    {A B C : Block} (hA : A ∈ P) (hB : B ∈ P) (hC : C ∈ P)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) :
    ¬ A ∪ C ⊆ A ∪ B ∧ ¬ Disjoint (A ∪ C) (A ∪ B) := by
  constructor
  · intro hs
    obtain ⟨c, hc⟩ := hP.1 C hC
    have hc' : c ∈ A ∪ B := hs (Finset.mem_union_right A hc)
    rcases Finset.mem_union.mp hc' with hca | hcb
    · exact Finset.disjoint_left.mp (hP.2 C hC A hA hAC.symm) hc hca
    · exact Finset.disjoint_left.mp (hP.2 C hC B hB hBC.symm) hc hcb
  · intro hd
    obtain ⟨a, ha⟩ := hP.1 A hA
    exact Finset.disjoint_left.mp hd
      (Finset.mem_union_left C ha) (Finset.mem_union_left B ha)

end GuideTies
