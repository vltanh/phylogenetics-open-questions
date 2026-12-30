module

public import LocusQuartets.RootAttachment

@[expose] public noncomputable section

namespace LocusQuartets.Root.Birth

/-- A triple in the daughter is completed by adjoining its outgroup
above the daughter root. A quartet needs no extra leaf. -/
def standalone (S : ℕ) (d : Tree) : Tree :=
  if 2 ∈ lineages S then
    if 3 ∈ lineages S then d else orderedJoin d (.leaf (2^(mat 3)))
  else if 3 ∈ lineages S then orderedJoin d (.leaf (2^(mat 2))) else d

/-- The genealogy contains all four marks, has no affected maternal copy,
and gives the same score as completing the daughter with exterior marks. -/
structure Realizes (S : ℕ) (d t : Tree) : Prop where
  on : t.On t.mask
  pure : Disjoint (lineages t.mask) (maternalLabels S)
  inside : d ∈ t.nodes
  full : colors (physical S) t.mask = 4
  same : ∀ (agg : Bool) (s : Split),
    complete (physical S) agg s d = score (physical S) agg s t 0 1

variable {a b i m S : ℕ} {d t : Tree}

theorem spec_pure (hd : Disjoint (lineages a) (lineages b))
    (ha : Disjoint (lineages a) (maternalLabels S))
    (hb : Disjoint (lineages b) (maternalLabels S)) : spec (physical S) a b = true := by
  rw [spec_physical hd]
  simp only [paralog,ha,hb,not_true_eq_false,and_false,decide_false,and_self]

theorem tags_pure (ht : t.On m) (hp : Disjoint (lineages t.mask) (maternalLabels S))
    (u : Pick) : tripleTags (physical S) u t = true := by
  induction ht with
  | leaf => rfl
  | @join n a b l r _ hd _ hl hr ihl ihr =>
    rw [Tree.mask,lineages_union,Finset.disjoint_union_left] at hp
    rw [← hl.mask_eq,← hr.mask_eq] at hd
    simp only [tripleTags, spec_pure hd hp.1 hp.2, ihl hp.1, ihr hp.2, ite_self, Bool.and_self]

private theorem mat_present (S i j : ℕ) :
    present (2^(mat i)) (lineages.symm (physicalCopies S j)) = if i = j then 1 else 0 := by
  have h (m : ℕ) : present (2^(mat i)) m = if mat i ∈ lineages m then 1 else 0 := by
    rw [← present_single]
    simp only [present, Nat.and_comm (2^(mat i))]
  simp only [h,Equiv.apply_symm_apply,mem_physicalCopies,mat_inj.eq_iff,mat_ne_dau,
    false_and,or_false]

private theorem leaf_choices (p : Pattern) (i : ℕ) : choices p (2^i) = 1 := by
  have h (n : ℕ) : max 1 (size (2^i &&& n)) = 1 := by
    apply max_eq_left
    rw [← lineages_card, lineages_inter]
    apply (Finset.card_le_card Finset.inter_subset_left).trans
    simp [lineages]
  simp only [choices,h,Nat.mul_one]

private theorem stem (hd : d.On (daughterMask m S)) (hc : colors (physical S) d.mask = 3)
    (hi : i ∉ lineages S) (hi' : i = 2 ∨ i = 3) :
    Realizes S d (orderedJoin d (.leaf (2^(mat i)))) := by
  have ht : d.On d.mask := by rwa [hd.mask_eq]
  have h₁ : Disjoint (lineages d.mask) (maternalLabels S) := by
    rw [hd.mask_eq]
    exact (loci_disjoint _).mono_left daughter_subset
  have hl : lineages (2^(mat i)) = {mat i} := by simp [lineages]
  have h₂ : Disjoint (lineages (2^(mat i))) (maternalLabels S) := by
    simp only [hl,Finset.disjoint_singleton_left,maternalLabels,Finset.mem_image,mat_inj.eq_iff,
      exists_eq_right,hi,not_false_eq_true]
  have h₃ : Disjoint (lineages d.mask) (lineages (2^(mat i))) := by
    rw [hd.mask_eq,daughter_labels,hl,Finset.disjoint_singleton_right]
    intro h
    obtain ⟨k,_,he⟩ := Finset.mem_image.mp h
    exact mat_ne_dau i k he.symm
  have hs := spec_pure h₃ h₁ h₂
  have h₄ : colors (physical S) (2^(mat i)) = 1 := by
    rcases hi' with rfl|rfl <;> simp only [colors,physical,mat_present] <;> decide
  refine ⟨?_,?_,(ordered_children _ _).1,?_,?_⟩
  · rw [ordered_mask]
    exact ordered_on ht (.leaf _ (by rw [Tree.mask,hl,Finset.card_singleton])) h₃
  · rw [ordered_mask,Tree.mask,lineages_union,Finset.disjoint_union_left]
    exact ⟨h₁,h₂⟩
  · rw [ordered_mask,Tree.mask,spec_colors hs,hc,h₄]
  · intro agg s
    rw [score_ordered]
    simp only [complete,score,Tree.mask,hs,ite_true,accepts,hc,h₄,leaf_choices]
    simp

theorem realizes_standalone (hm : lineages 31 ⊆ lineages m)
    (hx : 0 ∈ lineages S) (hy : 1 ∈ lineages S) (hd : d.On (daughterMask m S))
    (hc : 3 ≤ colors (birth S) 16) : Realizes S d (standalone S d) := by
  have he : colors (physical S) d.mask = colors (birth S) 16 := by
    rw [hd.mask_eq,← expand_daughter,expand_colors hm]
  rw [daughter_colors hx hy] at hc he
  rw [standalone]
  split
  next hz =>
    split
    next hw =>
      rw [ite_eq_left hz,ite_eq_left hw] at he
      refine ⟨by rwa [hd.mask_eq],?_,d.root_mem,he,?_⟩
      · rw [hd.mask_eq]
        exact (loci_disjoint _).mono_left daughter_subset
      · intro agg s
        rw [complete,he]
    next hw =>
      rw [ite_eq_left hz,ite_eq_right hw] at he
      exact stem hd he hw (.inr rfl)
  next hz =>
    split
    next hw =>
      rw [ite_eq_right hz,ite_eq_left hw] at he
      exact stem hd he hz (.inl rfl)
    next hw =>
      rw [ite_eq_right hz,ite_eq_right hw] at hc
      omega

end LocusQuartets.Root.Birth
