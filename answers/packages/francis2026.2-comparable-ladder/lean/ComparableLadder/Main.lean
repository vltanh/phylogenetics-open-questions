module

public import ComparableLadder.Collision
public import ComparableLadder.Recover

@[expose] public section

namespace ComparableLadder

private theorem singleton_labels (s : Slot) (e : ℕ) :
    extraLabels (singletonExtension s e) = [e] := by
  cases s <;> simp [extraLabels,slots,singletonExtension,Tree.leaves]

private theorem singleton_valid (s : Slot) (e : ℕ) (he : 4 ≤ e) :
    Valid (singletonExtension s e) := by
  simp [Valid,singleton_labels,he]

theorem single_leaf_matching (s t : Slot) (e : ℕ) (he : 4 ≤ e) :
    R false (singletonExtension s e) = R true (singletonExtension t e) ↔
      matchSlot s = some t := by
  constructor
  · intro h
    exact label_forced (singleton_valid s e he) (singleton_valid t e he)
      (e := e) (by simp [extra,singletonExtension,Tree.leaves])
      (by simp [extra,singletonExtension,Tree.leaves]) h
  · intro h
    apply matches_suffice
    intro i
    cases s <;> simp [matchSlot] at h <;> subst t <;>
      cases i <;> simp [matchSlot,singletonExtension] <;> exact Tree.Iso.leaf e

theorem extension_classification (f g : Extension) (hf : Valid f) (hg : Valid g)
    (sameLabels : (extraLabels f).toFinset = (extraLabels g).toFinset) :
    R false f = R true g ↔ Matches f g := by
  exact ⟨matches_necessary hf hg sameLabels,matches_suffice⟩

theorem elongation_separates (f g : Extension) (hf : Valid f) (hg : Valid g)
    (sameLabels : (extraLabels f).toFinset = (extraLabels g).toFinset)
    (stretch : f .vS ≠ [] ∨ f .sU ≠ []) :
    R false f ≠ R true g := by
  intro h
  have hm := matches_necessary hf hg sameLabels h
  rcases stretch with hv|hu
  · exact hv (show f .vS = [] ∧ g .vS = [] from hm .vS).1
  · exact hu (show f .sU = [] ∧ g .sU = [] from hm .sU).1

end ComparableLadder
