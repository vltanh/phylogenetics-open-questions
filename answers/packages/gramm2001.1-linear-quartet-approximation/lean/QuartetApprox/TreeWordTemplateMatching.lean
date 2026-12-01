module
public import QuartetApprox.TreeWordTemplateLabels
@[expose] public section
namespace QuartetApprox.TreeWordTemplate

theorem range_anchorList {b : Nat} (anchor : Fin b → Nat) :
    (List.range b).map (anchorLabel anchor)=List.ofFn anchor := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hib : i<b := by simpa only [List.length_map,List.length_range] using hi
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn,anchorLabel,dite_eq_left hib]

theorem actual_labels {b : Nat} (anchor : Fin b → Nat) (t : Tree Nat) (valid : onLabels b t) :
    (labels (rename (anchorLabel anchor) t)).Perm (List.ofFn anchor) := by
  have hp := valid.map (anchorLabel anchor)
  rw [range_anchorList] at hp
  simpa only [labels_rename] using hp

theorem sorted_actual_clade {b : Nat} (anchor : Fin b → Nat) (ordered : StrictMono anchor)
    (t : Tree Nat) (valid : onLabels b t) :
    (clade (rename (anchorLabel anchor) t)).sort (·≤·)=List.ofFn anchor := by
  have hp := actual_labels anchor t valid
  have hnd := List.nodup_ofFn_ofInjective ordered.injective
  have hperm : ((clade (rename (anchorLabel anchor) t)).sort (·≤·)).Perm (List.ofFn anchor) := by
    apply (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnd).mpr
    intro x
    simpa only [Finset.mem_sort,mem_clade] using hp.mem_iff (a := x)
  exact hperm.eq_of_pairwise' (Finset.pairwise_sort _ _)
    (List.pairwise_ofFn.mpr (by intro i j hij; exact (ordered hij).le))

theorem ordered_pair_mem (n i j : Nat) (hi : i<n) (hj : j<n) (hij : i<j) :
    [i,j]∈choose 2 (List.range n) := by
  rcases pair_in_choose (List.range n) i j (List.mem_range.mpr hi) (List.mem_range.mpr hj) (by omega) with h | h
  · exact h
  · have hs := List.pairwise_lt_range.sublist ((mem_choose 2 _ _).mp h).1
    have hji : j < i := by simpa using hs
    omega

theorem mem_choose2_anchorList {b : Nat} (anchor : Fin b → Nat) (pair : List Nat) :
    pair∈choose 2 (List.ofFn anchor) ↔ ∃ i j : Fin b,i<j ∧ pair=[anchor i,anchor j] := by
  rw [← range_anchorList anchor,choose_map,List.mem_map]
  constructor
  · rintro ⟨indices,hmem,rfl⟩
    have hs := (mem_choose 2 _ _).mp hmem
    obtain ⟨i,j,rfl⟩ := List.length_eq_two.mp hs.2
    have hi : i<b := List.mem_range.mp (hs.1.subset (by simp))
    have hj : j<b := List.mem_range.mp (hs.1.subset (by simp))
    have hp := List.pairwise_lt_range.sublist hs.1
    have hij : i < j := by simpa using hp
    exact ⟨⟨i,hi⟩,⟨j,hj⟩,hij,by simp [anchorLabel,hi,hj]⟩
  · rintro ⟨i,j,hij,rfl⟩
    exact ⟨[i.val,j.val],ordered_pair_mem b i.val j.val i.isLt j.isLt hij,by simp⟩

def pairIndices (b : Nat) : List (Fin b × Fin b) :=
  (List.finRange b).flatMap (fun i => ((List.finRange b).filter (fun j => decide (i<j))).map (fun j => (i,j)))

@[simp] theorem mem_pairIndices {b : Nat} (i j : Fin b) : (i,j)∈pairIndices b ↔ i<j := by
  simp [pairIndices]

def matching {b : Nat} (anchor : Fin b → Nat) (x : Nat) (t : Tree Nat) (e : Finset Nat) (data : Profile) : Bool :=
  (pairIndices b).all (fun pair => expected t e pair.1 pair.2
    (TreeWordPredictOrder.position x (anchor pair.1) (anchor pair.2)) ==
      data ([x,anchor pair.1,anchor pair.2].mergeSort (·≤·)))

/-- The actual source all-pairs predicate is exactly a finite collection
of literal prediction lookups and fixed-template tag comparisons. -/
theorem matching_correct {b : Nat} (anchor : Fin b → Nat) (ordered : StrictMono anchor)
    (x : Nat) (fresh : ∀ i,x≠anchor i) (t : Tree Nat) (valid : onLabels b t)
    (e : Finset Nat) (he : e∈edgeNames t) (data : Profile) :
    edgeMatches data (rename (anchorLabel anchor) t) x (e.image (anchorLabel anchor))=
      matching anchor x t e data := by
  rw [edgeMatches,sorted_actual_clade anchor ordered t valid]
  apply Bool.eq_iff_iff.mpr
  simp only [matching,List.all_eq_true,beq_iff_eq]
  constructor
  · intro h pair hp
    rcases pair with ⟨i,j⟩
    have hij : i < j := (mem_pairIndices i j).mp hp
    have hmem : [anchor i,anchor j]∈choose 2 (List.ofFn anchor) :=
      (mem_choose2_anchorList anchor _).mpr ⟨i,j,hij,rfl⟩
    have htag := h [anchor i,anchor j] hmem
    simpa only [expected_tag_sorted anchor ordered.injective x fresh t valid e he i j (ordered hij)] using htag
  · intro h pair hp
    obtain ⟨i,j,hij,rfl⟩ := (mem_choose2_anchorList anchor pair).mp hp
    have htag := h (i,j) ((mem_pairIndices i j).mpr hij)
    simpa only [expected_tag_sorted anchor ordered.injective x fresh t valid e he i j (ordered hij)] using htag

end QuartetApprox.TreeWordTemplate
