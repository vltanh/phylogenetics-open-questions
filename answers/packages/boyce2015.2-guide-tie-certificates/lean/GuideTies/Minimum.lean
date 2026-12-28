import GuideTies.Arithmetic
import GuideTies.Partition

namespace GuideTies

lemma minimum_swap {d : Matrix} {P : Partition} {A B : Block}
    (h : Minimum d P A B) : Minimum d P B A := by
  refine ⟨h.2.1, h.1, h.2.2.1.symm, ?_⟩
  intro C hC D hD hCD
  rw [average_symm d B A]
  exact h.2.2.2 C hC D hD hCD

lemma isolated_swap {d : Matrix} {P : Partition} {A B : Block}
    (h : Isolated d P A B) : Isolated d P B A := by
  intro C hC hCB hCA
  obtain ⟨ha, hb⟩ := h C hC hCA hCB
  rw [average_symm d B A]
  exact ⟨hb, ha⟩

lemma minimum_card {d : Matrix} {P : Partition} {A B : Block}
    (h : Minimum d P A B) : 1 < P.card := by
  exact Finset.one_lt_card.mpr ⟨A, h.1, B, h.2.1, h.2.2.1⟩

lemma minimum_exists (d : Matrix) (P : Partition) (hP : 1 < P.card) :
    ∃ A B, Minimum d P A B := by
  classical
  let E := (P.product P).filter (fun e : Event => e.1 ≠ e.2)
  obtain ⟨A, hA, B, hB, hAB⟩ := Finset.one_lt_card.mp hP
  have hE : E.Nonempty := ⟨(A, B), by simp [E, hA, hB, hAB]⟩
  obtain ⟨e, he, hmin⟩ := E.exists_min_image (fun e => average d e.1 e.2) hE
  have he' : e.1 ∈ P ∧ e.2 ∈ P ∧ e.1 ≠ e.2 := by
    simpa [E, and_assoc] using he
  refine ⟨e.1, e.2, he'.1, he'.2.1, he'.2.2, ?_⟩
  intro C hC D hD hCD
  exact hmin (C, D) (by simp [E, hC, hD, hCD])

/-- A global minimum survives a disjoint merge, by convexity of the actual mean. -/
lemma minimum_after {d : Matrix} {P : Partition} (hP : WellFormed P)
    {A B C D : Block} (hA : A ∈ P) (hB : B ∈ P) (hAB : A ≠ B)
    (hCD : Minimum d P C D)
    (hCA : C ≠ A) (hCB : C ≠ B) (hDA : D ≠ A) (hDB : D ≠ B) :
    Minimum d (join P A B) C D := by
  refine ⟨retained_mem _ _ _ _ hCD.1 hCA hCB,
    retained_mem _ _ _ _ hCD.2.1 hDA hDB, hCD.2.2.1, ?_⟩
  intro X hX Y hY hXY
  rcases (mem_join _ _ _ _).1 hX with rfl | ⟨hX, hXA, hXB⟩
  · rcases (mem_join _ _ _ _).1 hY with hYU | ⟨hY, hYA, hYB⟩
    · exact False.elim (hXY hYU.symm)
    · exact lower_union_left d A B Y (average d C D)
        (hP.1 A hA) (hP.1 B hB) (hP.1 Y hY)
        (hP.2 A hA B hB hAB)
        (hCD.2.2.2 A hA Y hY hYA.symm)
        (hCD.2.2.2 B hB Y hY hYB.symm)
  · rcases (mem_join _ _ _ _).1 hY with rfl | ⟨hY, _, _⟩
    · rw [average_symm d X (A ∪ B)]
      exact lower_union_left d A B X (average d C D)
        (hP.1 A hA) (hP.1 B hB) (hP.1 X hX)
        (hP.2 A hA B hB hAB)
        (hCD.2.2.2 A hA X hX hXA.symm)
        (hCD.2.2.2 B hB X hX hXB.symm)
    · exact hCD.2.2.2 X hX Y hY hXY

/-- A strict reciprocal minimum stays strict after any disjoint merge. -/
lemma isolated_after {d : Matrix} {P : Partition} (hP : WellFormed P)
    {A B C D : Block} (hAB : Minimum d P A B) (hs : Isolated d P A B)
    (hC : C ∈ P) (hD : D ∈ P) (hCD : C ≠ D)
    (hCA : C ≠ A) (hCB : C ≠ B) (hDA : D ≠ A) (hDB : D ≠ B) :
    Isolated d (join P C D) A B := by
  intro X hX hXA hXB
  rcases (mem_join _ _ _ _).1 hX with rfl | ⟨hX, _, _⟩
  · obtain ⟨haC, hbC⟩ := hs C hC hCA hCB
    obtain ⟨haD, hbD⟩ := hs D hD hDA hDB
    exact ⟨strict_union_right d A C D (average d A B)
        (hP.1 A hAB.1) (hP.1 C hC) (hP.1 D hD)
        (hP.2 C hC D hD hCD) haC haD,
      strict_union_right d B C D (average d A B)
        (hP.1 B hAB.2.1) (hP.1 C hC) (hP.1 D hD)
        (hP.2 C hC D hD hCD) hbC hbD⟩
  · exact hs X hX hXA hXB

lemma strict_partner {d : Matrix} {P : Partition} {A B C : Block}
    (hs : StrictMinimum d P A B) (hm : Minimum d P A C) : C = B := by
  by_contra hCB
  have hx := (hs.2 C hm.2.1 hm.2.2.1.symm hCB).1
  have hy := hm.2.2.2 A hs.1.1 B hs.1.2.1 hs.1.2.2.1
  exact (not_lt_of_ge hy) hx

lemma strict_minimum_swap {d : Matrix} {P : Partition} {A B : Block}
    (h : StrictMinimum d P A B) : StrictMinimum d P B A :=
  ⟨minimum_swap h.1, isolated_swap h.2⟩

/-- A competing legal merge either is the same unordered pair or is disjoint. -/
lemma same_or_disjoint {d : Matrix} {P : Partition} {A B C D : Block}
    (hs : StrictMinimum d P A B) (hm : Minimum d P C D) :
    (A = C ∧ B = D) ∨ (A = D ∧ B = C) ∨
      (A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D) := by
  by_cases hAC : A = C
  · subst C
    exact Or.inl ⟨rfl, (strict_partner hs hm).symm⟩
  by_cases hAD : A = D
  · subst D
    exact Or.inr (Or.inl ⟨rfl, (strict_partner hs (minimum_swap hm)).symm⟩)
  by_cases hBC : B = C
  · subst C
    have hDA := strict_partner (strict_minimum_swap hs) hm
    exact False.elim (hAD hDA.symm)
  by_cases hBD : B = D
  · subst D
    have hCA := strict_partner (strict_minimum_swap hs) (minimum_swap hm)
    exact False.elim (hAC hCA.symm)
  exact Or.inr (Or.inr ⟨hAC, hAD, hBC, hBD⟩)

/-- Literal UPGMA diamond, including the strict residual needed by the strip proof. -/
theorem strict_diamond {d : Matrix} {P : Partition} (hP : WellFormed P)
    {A B C D : Block} (hs : StrictMinimum d P A B) (hm : Minimum d P C D)
    (hAC : A ≠ C) (hAD : A ≠ D) (hBC : B ≠ C) (hBD : B ≠ D) :
    Minimum d (join P A B) C D ∧
    StrictMinimum d (join P C D) A B ∧
    join (join P A B) C D = join (join P C D) A B := by
  refine ⟨minimum_after hP hs.1.1 hs.1.2.1 hs.1.2.2.1 hm
      hAC.symm hBC.symm hAD.symm hBD.symm, ?_, ?_⟩
  · exact ⟨minimum_after hP hm.1 hm.2.1 hm.2.2.1 hs.1 hAC hAD hBC hBD,
      isolated_after hP hs.1 hs.2 hm.1 hm.2.1 hm.2.2.1
        hAC.symm hBC.symm hAD.symm hBD.symm⟩
  · exact join_commute hP hs.1.1 hs.1.2.1 hm.1 hm.2.1 hs.1.2.2.1 hm.2.2.1

end GuideTies
