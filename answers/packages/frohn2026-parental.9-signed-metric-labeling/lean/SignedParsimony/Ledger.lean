module

public import SignedParsimony.Program

set_option autoImplicit false

@[expose] public section

namespace SignedParsimony

open Finset Relation
open scoped Classical

variable {N : Network} {S : Finset ℕ} {label : Character} {A : Lineage} {x : Bits}

lemma bit_projection (labels : ∀ v ∈ N.leaves, label v ∈ S)
    (good : satisfies (rows N S label) x) :
    sourceLineage N S label (readLineage S x) ∧
      ppsCost N (readLineage S x) ≤ mass x (fees N S) := by
  obtain ⟨_,ok,hc⟩ := (all_rows _ _ _ _ labels).mp good
  refine ⟨ok,?_⟩
  rw [fee_mass]
  refine sum_le_sum ?_
  intro v hv
  apply card_le_card
  intro s hs
  exact mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hs).1).1,hc _ hv _ hs⟩

lemma read_encode (h : sourceLineage N S label A) (v : ℕ) (hv : v ∈ N.nodes) :
    readLineage S (encode N A) v = A v := by
  ext s
  simp [readLineage,encode]
  exact fun hs => h.2.1 _ hv hs

lemma bit_extension (labels : ∀ v ∈ N.leaves, label v ∈ S)
    (h : sourceLineage N S label A) :
    satisfies (rows N S label) (encode N A) ∧ mass (encode N A) (fees N S) = ppsCost N A := by
  constructor
  · apply (all_rows _ _ _ _ labels).mpr
    refine ⟨rfl,⟨?_,fun v _ => filter_subset _ _,?_,?_⟩,?_⟩
    · rw [read_encode h _ (root_in N),h.1]
    · intro v hv
      rw [read_encode h _ (mem_filter.mp hv).1,h.2.2.1 _ hv]
    · intro v hv
      rw [read_encode h _ (mem_erase.mp hv).2]
      refine (h.2.2.2 _ hv).trans (le_of_eq (sum_congr rfl ?_))
      intro u hu
      rw [read_encode h _ (source_in (parent_iff.mp hu))]
    intro v hv s hs
    have he : incoming N (readLineage S (encode N A)) v = incoming N A v := by
      apply biUnion_congr rfl
      intro u hu
      exact read_encode h _ (source_in (parent_iff.mp hu))
    rw [he,read_encode h _ (mem_erase.mp hv).2] at hs
    exact decide_eq_true hs
  rw [fee_mass]
  refine sum_congr rfl ?_
  intro v hv
  unfold charge
  congr 1
  ext s
  simp [encode]
  exact fun hs _ => h.2.1 _ (mem_erase.mp hv).2 hs

lemma constant_source (N : Network) (b : N.Binary) (S : Finset ℕ) (a : ℕ) (ha : a ∈ S)
    (label : Character) (labels : ∀ v ∈ N.leaves, label v ∈ S) :
    sourceLineage N S label (fun v => {if v ∈ N.leaves then label v else a}) := by
  refine ⟨card_singleton _,?_,?_,?_⟩
  · intro v _
    rw [singleton_subset_iff]
    split_ifs with h
    · exact labels _ h
    exact ha
  · intro v h
    simp [h]
  intro v hv
  simpa using card_pos.mpr (has_parent b (mem_erase.mp hv).2 (mem_erase.mp hv).1)

lemma source_witness (N : Network) (b : N.Binary) (S : Finset ℕ) (sub : S.Nonempty)
    (label : Character) (labels : ∀ v ∈ N.leaves, label v ∈ S) :
    ∃ A, sourceLineage N S label A := by
  obtain ⟨a,ha⟩ := sub
  exact ⟨_,constant_source N b S a ha label labels⟩

end SignedParsimony
