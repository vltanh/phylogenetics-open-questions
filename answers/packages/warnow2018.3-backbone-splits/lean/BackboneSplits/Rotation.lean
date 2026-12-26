module
public import BackboneSplits.Projection

@[expose] public section
namespace BackboneSplitsProof
open BackboneSplits Finset
variable {α : Type*} [DecidableEq α]
variable {T B : SplitFamily α} {V S s t : Finset α} {x a b : α}

lemma rotate_back (ha : a ∈ V) (hs : s ⊆ V) (hna : a ∉ s) (b : α) :
    restrictSplit V V a (restrictSplit V V b s) = s := by
  ext z
  by_cases hz : z ∈ V
  · rw [oriented_mem hz Subset.rfl, oriented_mem ha Subset.rfl, oriented_mem hz Subset.rfl]
    tauto
  · simp [restrictSplit,hz,show z ∉ s from fun h => hz (hs h)]

lemma rotate_pos (hT : Binary V a T) (hs : s ∈ T) (b : α) :
    (restrictSplit V V b s).Nonempty := by
  by_cases h : b ∈ s
  · exact ⟨a,(oriented_mem hT.1 Subset.rfl).mpr (by have := binary_no hT hs; tauto)⟩
  obtain ⟨z,hz⟩ := binary_nonempty hT hs
  exact ⟨z,(oriented_mem (binary_sub hT hs hz) Subset.rfl).mpr (by tauto)⟩

lemma rotate_nested (hT : Binary V a T) (hs : s ∈ T) (ht : t ∈ T) (b : α) :
    restrictSplit V V b s ⊆ restrictSplit V V b t ∨
    restrictSplit V V b t ⊆ restrictSplit V V b s ∨
    Disjoint (restrictSplit V V b s) (restrictSplit V V b t) := by
  have hh := binary_nested hT s hs t ht
  unfold restrictSplit
  split <;> split <;> grind [Finset.disjoint_left]

lemma reanchor (hT : Binary V a T) (hb : b ∈ V) :
    Binary V b (BackboneSplits.restrict V V b T) := by
  have herm : BackboneSplits.restrict V V b T = T.image (restrictSplit V V b) := by
    refine erase_eq_of_notMem ?_
    intro h
    obtain ⟨s,hs,he⟩ := mem_image.mp h
    exact (rotate_pos hT hs b).ne_empty he
  rw [herm]
  refine ⟨hb,hT.2.1,?_,?_,?_,?_,?_⟩
  · intro s hs
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
    refine ⟨rotate_pos hT ht _, inter_subset_right, ?_⟩
    rw [oriented_mem hb Subset.rfl]
    tauto
  · intro x hx hn
    by_cases h : x = a
    · subst x
      refine mem_image.mpr ⟨V.erase a,hT.2.2.2.2.1,?_⟩
      ext z
      simp [restrictSplit,hb,Ne.symm hn]
      grind
    · exact mem_image.mpr ⟨_,hT.2.2.2.1 x hx h,by simp [restrictSplit,Ne.symm hn,hx]⟩
  · by_cases h : b = a
    · subst b
      exact mem_image.mpr ⟨V.erase a,hT.2.2.2.2.1,by simp [restrictSplit]⟩
    · refine mem_image.mpr ⟨_,hT.2.2.2.1 b hb h,?_⟩
      ext z
      simp [restrictSplit]
      tauto
  · intro s hs t ht
    obtain ⟨_,hu,rfl⟩ := mem_image.mp hs
    obtain ⟨_,hv,rfl⟩ := mem_image.mp ht
    exact rotate_nested hT hu hv b
  rw [← binary_size hT,card_image_iff]
  intro s hs t ht hh
  rw [← rotate_back hT.1 (binary_sub hT hs) (binary_no hT hs) b,
    ← rotate_back hT.1 (binary_sub hT ht) (binary_no hT ht) b]
  exact congrArg _ hh

lemma rotate_restrict (hS : S ⊆ V) :
    traceOn (BackboneSplits.restrict V V b T) S = BackboneSplits.restrict V S b T := by
  have h (s : Finset α) : restrictSplit V V b s ∩ S = restrictSplit V S b s := by
    rw [restrictSplit,inter_assoc,inter_eq_right.mpr hS]
    rfl
  ext d
  rw [trace_mem,BackboneSplits.restrict,BackboneSplits.restrict,mem_erase]
  constructor
  · rintro ⟨hn,t,ht,rfl⟩
    obtain ⟨s,hs,rfl⟩ := mem_image.mp (mem_erase.mp ht).2
    exact ⟨hn.ne_empty,mem_image.mpr ⟨_,hs,(h _).symm⟩⟩
  rintro ⟨hn,ht⟩
  obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
  refine ⟨ne_empty_iff_nonempty.mp hn,_,mem_erase.mpr ⟨?_,mem_image_of_mem _ hs⟩,h _⟩
  intro h0
  exact hn (by rw [← h,h0,empty_inter])

lemma rotated_binary (hT : Binary V a T) (hS : S ⊆ V) (hb : b ∈ S) (hcard : 3 ≤ S.card) :
    Binary S b (BackboneSplits.restrict V S b T) := by
  rw [← rotate_restrict hS]
  exact binary_restrict (reanchor hT (hS hb)) hS hb hcard

end BackboneSplitsProof
