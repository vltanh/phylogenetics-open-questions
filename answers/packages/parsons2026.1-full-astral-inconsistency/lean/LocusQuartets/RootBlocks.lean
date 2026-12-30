module

public import LocusQuartets.RootOriginal

@[expose] public section

namespace LocusQuartets.Root.Birth

/-- Slot 4 expands to all affected daughter leaves. All other slots
expand to the single maternal copy entering that slot. -/
def block (m S i : ℕ) :=
  if i = 4 then (affected m S).image dau else {mat i}

def expandMask (m S a : ℕ) := lineages.symm ((lineages a).biUnion (block m S))

variable {a b i j m S : ℕ}

theorem affected_iff : i ∈ affected m S ↔ i ≠ 4 ∧ i ∈ lineages m ∧ i ∈ lineages S := by
  rw [affected, Finset.mem_erase, Finset.mem_inter]

theorem daughter_labels :
    lineages (daughterMask m S) = (affected m S).image dau := lineages.apply_symm_apply _

theorem daughter_subset :
    lineages (daughterMask m S) ⊆ daughterLabels S := by
  rw [daughter_labels]
  intro k hk
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
  exact Finset.mem_image_of_mem _ (affected_iff.mp hi).2.2

theorem mem_daughter : dau i ∈ lineages (daughterMask m S) ↔ i ∈ affected m S := by
  simp only [daughter_labels,Finset.mem_image,dau_inj.eq_iff,exists_eq_right]

theorem expand_union (m S a b : ℕ) :
    expandMask m S (a ||| b) = expandMask m S a ||| expandMask m S b := by
  apply lineages.injective
  simp only [expandMask,lineages_union,Equiv.apply_symm_apply,Finset.union_biUnion]

theorem expand_leaf (m S i : ℕ) :
    lineages (expandMask m S (2^i)) = block m S i := by
  rw [expandMask,Equiv.apply_symm_apply,show lineages (2^i) = {i} by simp [lineages],
    Finset.singleton_biUnion]

theorem expand_daughter (m S : ℕ) : expandMask m S 16 = daughterMask m S := by
  apply lineages.injective
  rw [show (16:ℕ) = 2^4 from rfl,expand_leaf,block,ite_eq_left rfl,daughter_labels]

theorem expand_mother (m S : ℕ) (hi : i ≠ 4) :
    expandMask m S (2^i) = 2^(mat i) := by
  apply lineages.injective
  rw [expand_leaf,block,ite_eq_right hi]
  simp [lineages]

theorem mem_expand : i ∈ lineages (expandMask m S a) ↔
    ∃ j ∈ lineages a, i ∈ block m S j := by
  rw [expandMask,Equiv.apply_symm_apply,Finset.mem_biUnion]

theorem mat_mem : mat i ∈ lineages (expandMask m S a) ↔ i ∈ lineages a ∧ i ≠ 4 := by
  rw [mem_expand]
  constructor
  · rintro ⟨j,hj,h⟩
    rw [block] at h
    split at h
    next =>
      obtain ⟨z,_,he⟩ := Finset.mem_image.mp h
      exact (mat_ne_dau i z he.symm).elim
    next hn =>
      rw [mat_inj (Finset.mem_singleton.mp h)]
      exact ⟨hj,hn⟩
  · rintro ⟨hi,hn⟩
    exact ⟨i,hi,by rw [block,ite_eq_right hn]; exact Finset.mem_singleton_self _⟩

theorem dau_mem : dau i ∈ lineages (expandMask m S a) ↔
    4 ∈ lineages a ∧ i ∈ affected m S := by
  rw [mem_expand]
  constructor
  · rintro ⟨j,hj,h⟩
    rw [block] at h
    split at h
    next he =>
      simp only [Finset.mem_image,dau_inj.eq_iff,exists_eq_right] at h
      exact ⟨he ▸ hj,h⟩
    next =>
      exact (mat_ne_dau j i (Finset.mem_singleton.mp h).symm).elim
  · rintro ⟨ha,hi⟩
    exact ⟨4,ha,by rw [block,ite_eq_left rfl]; exact Finset.mem_image_of_mem _ hi⟩

private theorem blocks_disjoint (m S : ℕ) (hne : i ≠ j) :
    Disjoint (block m S i) (block m S j) := by
  rw [block,block]
  split <;> split
  · subst i j
    contradiction
  · rw [Finset.disjoint_singleton_right]
    intro h
    obtain ⟨k,_,he⟩ := Finset.mem_image.mp h
    exact mat_ne_dau j k he.symm
  · rw [Finset.disjoint_singleton_left]
    intro h
    obtain ⟨k,_,he⟩ := Finset.mem_image.mp h
    exact mat_ne_dau i k he.symm
  · rw [Finset.disjoint_singleton_left,Finset.mem_singleton]
    exact fun he => hne (mat_inj he)

theorem expand_disjoint (m S : ℕ) (hd : Disjoint (lineages a) (lineages b)) :
    Disjoint (lineages (expandMask m S a)) (lineages (expandMask m S b)) := by
  apply Finset.disjoint_left.mpr
  intro k hk hk'
  obtain ⟨i,hi,h⟩ := mem_expand.mp hk
  obtain ⟨j,hj,h'⟩ := mem_expand.mp hk'
  have he : i ≠ j := fun h => Finset.disjoint_left.mp hd hi (h.symm ▸ hj)
  exact Finset.disjoint_left.mp (blocks_disjoint m S he) h h'

end LocusQuartets.Root.Birth
