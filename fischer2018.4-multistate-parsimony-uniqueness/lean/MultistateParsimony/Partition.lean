import MultistateParsimony.Defs

namespace MultistateParsimony
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Erasure witnesses used in the tree application have exactly one singleton;
the two other blocks each contain at least two taxa. -/


/-- Distinct singleton labels cannot give the same valid ternary partition. -/
theorem singleton_label_unique {w v : α × Finset α}
    (hv : ValidWitness v) (h : singletonPartition w = singletonPartition v) :
    w.1 = v.1 := by
  have hm : ({w.1} : Finset α) ∈ singletonPartition v := by
    rw [← h]
    simp [singletonPartition]
  simp only [singletonPartition,mem_insert,mem_singleton] at hm
  rcases hm with hm | hm | hm
  · simpa using hm
  · have hh := congrArg Finset.card hm
    simp only [card_singleton] at hh
    have hc := hv.2.1
    omega
  · have hh := congrArg Finset.card hm
    simp only [card_singleton] at hh
    have hc := hv.2.2
    omega

theorem singleton_side_cases {w v : α × Finset α}
    (hw : ValidWitness w) (h : singletonPartition w = singletonPartition v) :
    w.2 = v.2 ∨ w.2 = univ \ insert v.1 v.2 := by
  have hm : w.2 ∈ singletonPartition v := by
    rw [← h]
    simp [singletonPartition]
  simp only [singletonPartition,mem_insert,mem_singleton] at hm
  rcases hm with hm | hm | hm
  · have hh := congrArg Finset.card hm
    simp only [card_singleton] at hh
    have hc := hw.2.1
    omega
  · exact Or.inl hm
  · exact Or.inr hm

/-- The second factor two is *not* another loss in the split-deck bound:
this fiber translates oriented deck witnesses to unordered partitions,
while oriented binary split losses have the same factor two. -/
theorem singleton_partition_fiber_le_two
    (W : Finset (α × Finset α)) (valid : ∀ w ∈ W, ValidWitness w)
    (P : Finset (Finset α)) :
    (W.filter (fun w => singletonPartition w = P)).card ≤ 2 := by
  let F := W.filter (fun w => singletonPartition w = P)
  by_cases hf : F.Nonempty
  · obtain ⟨v,hv⟩ := hf
    have hvW := (mem_filter.mp hv).1
    have hvP := (mem_filter.mp hv).2
    have maps : ∀ w ∈ F, w.2 ∈ {v.2, univ \ insert v.1 v.2} := by
      intro w hw
      have hwW := (mem_filter.mp hw).1
      have hwP := (mem_filter.mp hw).2
      have h := singleton_side_cases (valid w hwW) (hwP.trans hvP.symm)
      simpa using h
    have inj : (F : Set (α × Finset α)).InjOn Prod.snd := by
      intro w hw z hz hside
      have hwP := (mem_filter.mp hw).2
      have hzP := (mem_filter.mp hz).2
      have hlabel := singleton_label_unique (valid z (mem_filter.mp hz).1)
        (hwP.trans hzP.symm)
      exact Prod.ext hlabel hside
    have hc := Finset.card_le_card_of_injOn
      (s := F) (t := {v.2,univ \ insert v.1 v.2}) Prod.snd maps inj
    have ht : ({v.2,univ \ insert v.1 v.2} : Finset (Finset α)).card ≤ 2 := by
      by_cases h : v.2 = univ \ insert v.1 v.2 <;> simp [h]
    exact le_trans hc ht
  · have he : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hf
    change F.card ≤ 2
    rw [he]
    simp

end MultistateParsimony
