module

public import OneComponentNormal.MarkSplit
public import OneComponentNormal.Relabel

@[expose] public section

namespace OneComponentNormal.Core

/-- Shared double marks are exactly those allocated to neither child twice. -/
theorem markRemainder_card (S D : Finset ℕ)
    (p : Finset ℕ × (Finset ℕ × Finset ℕ)) (hp : p ∈ markCodes S D) :
    ((D \ p.2.1) \ p.2.2).card = D.card - p.2.1.card - p.2.2.card := by
  rcases (mem_markCodes S D p).mp hp with ⟨_, hL, hR⟩
  rw [Finset.card_sdiff_of_subset hR, Finset.card_sdiff_of_subset hL]

theorem encodeMarks_profile (S D : Finset ℕ) (hSD : Disjoint S D)
    (p : Finset ℕ × (Finset ℕ × Finset ℕ)) (hp : p ∈ markCodes S D) :
    encodeMarks D p = (p.1 ∪ ((D \ p.2.1) \ p.2.2)).val + p.2.1.val + p.2.1.val := by
  rcases (mem_markCodes S D p).mp hp with ⟨hA, hL, hR⟩
  apply Multiset.ext.mpr
  intro x
  rw [count_encodeMarks S D hSD p hp x]
  have hAD : x ∈ p.1 → x ∉ D := fun h => Finset.disjoint_left.mp hSD (hA h)
  have hLD : x ∈ p.2.1 → x ∈ D := fun h => hL h
  have hRD : x ∈ p.2.2 → x ∈ D := fun h => (Finset.mem_sdiff.mp (hR h)).1
  have hRL : x ∈ p.2.2 → x ∉ p.2.1 := fun h => (Finset.mem_sdiff.mp (hR h)).2
  simp only [Multiset.count_add, Multiset.count_eq_of_nodup (Finset.nodup _),
    Finset.mem_val, Finset.mem_union, Finset.mem_sdiff]
  split_ifs <;> simp_all

theorem complement_encodeMarks_profile (S D : Finset ℕ) (hSD : Disjoint S D)
    (p : Finset ℕ × (Finset ℕ × Finset ℕ)) (hp : p ∈ markCodes S D) :
    S.val + D.val + D.val - encodeMarks D p =
      ((S \ p.1) ∪ ((D \ p.2.1) \ p.2.2)).val + p.2.2.val + p.2.2.val := by
  rcases (mem_markCodes S D p).mp hp with ⟨hA, hL, hR⟩
  apply Multiset.ext.mpr
  intro x
  rw [Multiset.count_sub, count_encodeMarks S D hSD p hp x]
  have hAS : x ∈ p.1 → x ∈ S := fun h => hA h
  have hSDx : x ∈ S → x ∉ D := fun h => Finset.disjoint_left.mp hSD h
  have hLD : x ∈ p.2.1 → x ∈ D := fun h => hL h
  have hRD : x ∈ p.2.2 → x ∈ D := fun h => (Finset.mem_sdiff.mp (hR h)).1
  have hRL : x ∈ p.2.2 → x ∉ p.2.1 := fun h => (Finset.mem_sdiff.mp (hR h)).2
  simp only [Multiset.count_add, Multiset.count_eq_of_nodup (Finset.nodup _),
    Finset.mem_val, Finset.mem_union, Finset.mem_sdiff]
  split_ifs <;> simp_all

theorem encodeMarks_profile_disjoint (S D : Finset ℕ) (hSD : Disjoint S D)
    (p : Finset ℕ × (Finset ℕ × Finset ℕ)) (hp : p ∈ markCodes S D) :
    Disjoint (p.1 ∪ ((D \ p.2.1) \ p.2.2)) p.2.1 := by
  rcases (mem_markCodes S D p).mp hp with ⟨hA, hL, _⟩
  apply Finset.disjoint_left.mpr
  intro x hx hy
  rcases Finset.mem_union.mp hx with ha | hq
  · exact Finset.disjoint_left.mp hSD (hA ha) (hL hy)
  · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hq).1).2 hy

theorem complement_encodeMarks_profile_disjoint (S D : Finset ℕ) (hSD : Disjoint S D)
    (p : Finset ℕ × (Finset ℕ × Finset ℕ)) (hp : p ∈ markCodes S D) :
    Disjoint ((S \ p.1) ∪ ((D \ p.2.1) \ p.2.2)) p.2.2 := by
  rcases (mem_markCodes S D p).mp hp with ⟨_, _, hR⟩
  apply Finset.disjoint_left.mpr
  intro x hx hy
  rcases Finset.mem_union.mp hx with hs | hq
  · exact Finset.disjoint_left.mp hSD (Finset.mem_sdiff.mp hs).1
      (Finset.mem_sdiff.mp (hR hy)).1
  · exact (Finset.mem_sdiff.mp hq).2 hy

/-- The first child's full marked profile compresses to its three cardinalities. -/
theorem profileCount_encodeMarks (U S D : Finset ℕ) (hSD : Disjoint S D)
    (p : Finset ℕ × (Finset ℕ × Finset ℕ)) (hp : p ∈ markCodes S D) :
    profileCount U (encodeMarks D p) =
      scalarCount U.card (p.1.card + (D.card - p.2.1.card - p.2.2.card)) p.2.1.card := by
  rw [encodeMarks_profile S D hSD p hp, ← count_eq_profileCount]
  rw [count_eq_scalarCount _ _ _ (encodeMarks_profile_disjoint S D hSD p hp)]
  have hAQ : Disjoint p.1 ((D \ p.2.1) \ p.2.2) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp hSD (((mem_markCodes S D p).mp hp).1 hx)
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).1
  rw [Finset.card_union_of_disjoint hAQ, markRemainder_card S D p hp]

/-- The complementary child's full marked profile has the expected cardinalities. -/
theorem profileCount_complement_encodeMarks (U S D : Finset ℕ) (hSD : Disjoint S D)
    (p : Finset ℕ × (Finset ℕ × Finset ℕ)) (hp : p ∈ markCodes S D) :
    profileCount U (S.val + D.val + D.val - encodeMarks D p) =
      scalarCount U.card (S.card - p.1.card + (D.card - p.2.1.card - p.2.2.card)) p.2.2.card := by
  rw [complement_encodeMarks_profile S D hSD p hp, ← count_eq_profileCount]
  rw [count_eq_scalarCount _ _ _ (complement_encodeMarks_profile_disjoint S D hSD p hp)]
  have hSQ : Disjoint (S \ p.1) ((D \ p.2.1) \ p.2.2) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp hSD (Finset.mem_sdiff.mp hx).1
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).1
  rw [Finset.card_union_of_disjoint hSQ,
    Finset.card_sdiff_of_subset ((mem_markCodes S D p).mp hp).1,
    markRemainder_card S D p hp]

end OneComponentNormal.Core
