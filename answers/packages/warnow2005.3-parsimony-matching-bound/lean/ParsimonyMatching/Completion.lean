module

public import ParsimonyMatching.Orientation

@[expose] public noncomputable section

open ParsimonyMatching Finset

namespace ParsimonyMatchingProof

variable {X : Type} [Fintype X] [DecidableEq X]
variable {s t u : Finset X} {f g : Finset (Finset X)}

/-- `lem:binary` A binary system displays any compatible nontrivial split. -/
theorem binary_maximal {X : Type} [Fintype X] [DecidableEq X]
    {s : Finset X} {f : Finset (Finset X)}
    (r : X) (hx : 3 ≤ Fintype.card X) (hf : binarySystem f)
    (hs : nontrivial s) (hc : ∀ t ∈ f, compatible s t) : displays f s := by
  have h := binary_sat r hx hf
  obtain ⟨h₁,h₂,h₃⟩ := oriented r hs
  rw [has_side r]
  refine (mem_insert.mp (h.2 _ h₁ h₂ ?_)).resolve_left h₃
  intro t ht
  rcases mem_insert.mp ht with rfl|ht
  · exact Or.inl h₁
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
  exact (nested_iff r).mp (hc _ hu)

/-- `lem:binary` Compatible nontrivial splits extend to a binary split system. -/
theorem binary_completion {X : Type} [Fintype X] [DecidableEq X]
    (f : Finset (Finset X)) (hx : 3 ≤ Fintype.card X)
    (hc : compatibleFamily f) (hs : ∀ s ∈ f, nontrivial s) :
    ∃ g, binarySystem g ∧ «extends» f g := by
  obtain ⟨r,_⟩ := card_pos.mp (show 0 < (univ : Finset X).card by rw [card_univ]; omega)
  have hr := cap_card r
  obtain ⟨g,hsub,hg⟩ := saturated_extension (orient_family r hc hs)
  have hm := hg.2 (cap r) Subset.rfl (by omega)
    (fun u h => Or.inr (Or.inl (hg.1.1 _ h).1))
  have hid (s) (h : s ∈ g.erase (cap r)) : side r s = s :=
    side_id (hg.1.1 _ (mem_erase.mp h).2).1
  refine ⟨g.erase (cap r),⟨?_,?_,?_,?_⟩,?_⟩
  · intro s hu t hv
    rw [nested_iff r,hid _ hu,hid _ hv]
    exact hg.1.2 _ (mem_erase.mp hu).2 _ (mem_erase.mp hv).2
  · intro s hu
    obtain ⟨hh,hi⟩ := mem_erase.mp hu
    obtain ⟨hu,hc⟩ := hg.1.1 _ hi
    exact (oriented_criterion (r := r) (fun h => (mem_erase.mp (hu h)).1 rfl)).mpr ⟨hu,hc,hh⟩
  · intro s hu t hv
    rw [side_eq r,hid _ hu,hid _ hv]; exact id
  · rw [card_erase_of_mem hm,saturated_card hg]; omega
  intro s hu
  exact ⟨_,mem_erase.mpr ⟨(oriented r (hs _ hu)).2.2,hsub (mem_image_of_mem (side r) hu)⟩,
    side_same r s⟩

lemma same_swap (h : sameSplit s t) : sameSplit t s := by
  rcases h with rfl|rfl
  · exact Or.inl rfl
  exact Or.inr opposite_invol

lemma same_trans (h : sameSplit s t) (h' : sameSplit t u) : sameSplit s u := by
  rcases h with rfl|rfl
  · exact h'
  simpa only [sameSplit,opposite_invol,or_comm] using h'

lemma display_same (h : sameSplit s t) (h' : displays f t) : displays f s := by
  obtain ⟨u,hu,h''⟩ := h'
  exact ⟨u,hu,same_trans h h''⟩

lemma display_mem (h : s ∈ f) : displays f s := ⟨_,h,Or.inl rfl⟩

lemma display_ext (h : «extends» f g) (h' : displays f s) : displays g s := by
  obtain ⟨u,hu,h''⟩ := h'
  exact display_same h'' (h _ hu)

lemma display_nt (hb : binarySystem f) (hd : displays f s) : nontrivial s := by
  obtain ⟨a,ha,ha'⟩ := hd
  exact (same_nontriv ha').mpr (hb.2.1 _ ha)

variable {y : Finset X} {r : ↥y}

omit [Fintype X] in
@[simp] lemma mem_proj {u : ↥y} : u ∈ projected y s ↔ u.val ∈ s := by simp [projected]

omit [Fintype X] in
lemma proj_mono (y : Finset X) (h : s ⊆ t) : projected y s ⊆ projected y t := by
  intro x hx; exact mem_proj.mpr (h (mem_proj.mp hx))

omit [Fintype X] in
lemma proj_disjoint (y : Finset X) (h : Disjoint s t) :
    Disjoint (projected y s) (projected y t) :=
  disjoint_left.mpr fun _ hx hy => disjoint_left.mp h (mem_proj.mp hx) (mem_proj.mp hy)

@[simp] lemma proj_opp : projected y (opposite s) = opposite (projected y s) := by ext; simp

lemma proj_same (y : Finset X) (h : sameSplit s t) :
    sameSplit (projected y s) (projected y t) := by
  rcases h with rfl|rfl
  · exact Or.inl rfl
  exact Or.inr proj_opp.symm

lemma proj_comp (y : Finset X) (h : compatible s t) :
    compatible (projected y s) (projected y t) := by
  rcases h with h|h|h|h
  · exact Or.inl (proj_disjoint y h)
  · exact Or.inr (Or.inl (by simpa only [proj_opp] using proj_disjoint y h))
  · exact Or.inr (Or.inr (Or.inl (by simpa only [proj_opp] using proj_disjoint y h)))
  exact Or.inr (Or.inr (Or.inr (by simpa only [proj_opp] using proj_disjoint y h)))

lemma side_proj : projected y (side r.val s) = side r (projected y s) := by
  by_cases h : r.val ∈ s <;> simp [side,h]

lemma proj_nt (h : nontrivial (projected y s)) : nontrivial s := by
  have hle (a) : (projected y a).card ≤ a.card := by
    have hsub : (projected y a).image Subtype.val ⊆ a := by
      intro x hx
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      exact mem_proj.mp hu
    simpa only [card_image_of_injective _ Subtype.val_injective] using card_le_card hsub
  exact ⟨h.1.trans (hle _),h.2.trans (by simpa only [proj_opp] using hle (opposite s))⟩

lemma trivial_comp (h : ¬nontrivial s) (t : Finset X) : compatible s t := by
  have small (u : Finset X) (hu : u.card < 2) : compatible u t := by
    by_cases hd : Disjoint u t
    · exact Or.inl hd
    obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp hd
    right; right; left
    refine disjoint_left.mpr fun v hv hv' => ?_
    have hne : x ≠ v := fun he => mem_opposite.mp hv' (he ▸ hy)
    exact hu.not_ge (one_lt_card.mpr ⟨x,hx,v,hv,hne⟩)
  by_cases hu : s.card < 2
  · exact small _ hu
  exact comp_opp.mp (small _ (by unfold nontrivial at h; omega))

end ParsimonyMatchingProof
