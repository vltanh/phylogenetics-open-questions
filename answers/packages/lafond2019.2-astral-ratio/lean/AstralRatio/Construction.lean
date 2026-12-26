module

public import AstralRatio.Comb

@[expose] public section

namespace AstralRatio

open AstralHierarchy

variable {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]

/-- The outgroup is attached externally at the root. The D-tail may be empty. -/
def relocated (tail : List α) (left right : AstralHierarchy.Tree α) (x : α) : AstralHierarchy.Tree α :=
  prepend tail (.fork left (.fork (.leaf x) right))

def central (tail : List α) (left right : AstralHierarchy.Tree α) : AstralHierarchy.Tree α :=
  prepend tail (.fork left right)

def allowedClusters (tail : List α) (left : ι → AstralHierarchy.Tree α)
    (right : AstralHierarchy.Tree α) (move : ι → α) : Finset (Finset α) :=
  Finset.univ.biUnion (fun i => clusters (relocated tail (left i) right (move i)))

theorem relocated_leaves (tail : List α) (left right : AstralHierarchy.Tree α) (x : α)
    (A C : Finset α) (hx : x ∈ A)
    (hl : leaves left = A.erase x) (hr : leaves right = C) :
    leaves (relocated tail left right x) = tail.toFinset ∪ (A ∪ C) := by
  simp only [relocated, leaves_prepend, leaves, hl, hr]
  ext a
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
  by_cases h : a = x
  · subst a
    simp [hx]
  · simp [h]

theorem relocated_valid (tail : List α) (left right : AstralHierarchy.Tree α) (x : α)
    (A C : Finset α) (hx : x ∈ A)
    (hl : leaves left = A.erase x) (hr : leaves right = C)
    (hleft : Valid left) (hright : Valid right) (hAC : Disjoint A C)
    (htail : tail.Nodup) (hdis : Disjoint tail.toFinset (A ∪ C)) :
    Valid (relocated tail left right x) := by
  apply valid_prepend tail
  · refine ⟨hleft, ⟨True.intro, hright, ?_⟩, ?_⟩
    · simp only [leaves, hr, Finset.disjoint_singleton_left]
      exact fun hc => Finset.disjoint_left.mp hAC hx hc
    · rw [hl]
      simp only [leaves, hr]
      apply Finset.disjoint_left.mpr
      intro a ha hb
      rcases Finset.mem_union.mp hb with hb | hb
      · have hax : a = x := Finset.mem_singleton.mp hb
        exact (Finset.mem_erase.mp ha).1 hax
      · exact Finset.disjoint_left.mp hAC (Finset.mem_erase.mp ha).2 hb
  · exact htail
  · have hinner : leaves (.fork left (.fork (.leaf x) right)) = A ∪ C := by
      simp only [leaves, hl, hr]
      ext a
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
      by_cases h : a = x
      · subst a; simp [hx]
      · simp [h]
    rw [hinner]
    exact hdis

/-- A complete classification of all input clusters sufficient for the missing
    central-split argument. These are literal clusters of the constructed trees. -/
theorem relocated_cluster_cases (tail : List α) (left right : AstralHierarchy.Tree α) (x : α)
    (A C S : Finset α) (hx : x ∈ A)
    (hl : leaves left = A.erase x) (hr : leaves right = C)
    (hS : S ∈ clusters (relocated tail left right x)) :
    S ⊆ A.erase x ∨ S ⊆ C ∨ S = insert x C ∨ A ∪ C ⊆ S ∨ S.card = 1 := by
  have hinner : leaves (.fork left (.fork (.leaf x) right)) = A ∪ C := by
    simp only [leaves, hl, hr]
    ext a
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
    by_cases h : a = x
    · subst a; simp [hx]
    · simp [h]
  rcases cluster_prepend_cases tail (.fork left (.fork (.leaf x) right)) hS with
      h | ⟨a, ha, heq⟩ | h
  · simp only [clusters, Finset.mem_insert, Finset.mem_union,
      Finset.mem_singleton] at h
    rcases h with h | h | h | h | h
    · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
      rw [h, ← hinner]
      exact Finset.Subset.rfl
    · exact Or.inl (by simpa [hl] using cluster_subset_leaves left h)
    · exact Or.inr (Or.inr (Or.inl (by simpa [leaves, hr] using h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by simp [h]))))
    · exact Or.inr (Or.inl (by simpa [hr] using cluster_subset_leaves right h))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by simp [heq]))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by simpa [hinner] using h))))

theorem laminar_singleton (A : Finset α) (x : α) : Laminar A {x} := by
  by_cases hx : x ∈ A
  · exact Or.inr (Or.inr (Finset.singleton_subset_iff.mpr hx))
  · exact Or.inl (Finset.disjoint_singleton_right.mpr hx)

theorem only_crossing_cluster (tail : List α) (left right : AstralHierarchy.Tree α) (x : α)
    (A C S : Finset α) (hx : x ∈ A)
    (hl : leaves left = A.erase x) (hr : leaves right = C)
    (hAC : Disjoint A C) (hS : S ∈ clusters (relocated tail left right x))
    (hcross : ¬ Laminar A S) : S = insert x C := by
  rcases relocated_cluster_cases tail left right x A C S hx hl hr hS with
      h | h | h | h | h
  · exact False.elim (hcross (Or.inr (Or.inr
      (Finset.Subset.trans h (Finset.erase_subset _ _)))))
  · exact False.elim (hcross (Or.inl (hAC.mono Finset.Subset.rfl h)))
  · exact h
  · exact False.elim (hcross (Or.inr (Or.inl
      (Finset.Subset.trans Finset.subset_union_left h))))
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
    exact False.elim (hcross (laminar_singleton A a))

theorem central_missing_input (tail : List α) (left right : AstralHierarchy.Tree α) (x : α)
    (A C : Finset α) (hx : x ∈ A) (hA : 2 ≤ A.card) (hC : C.Nonempty)
    (hl : leaves left = A.erase x) (hr : leaves right = C)
    (hAC : Disjoint A C) : A ∉ clusters (relocated tail left right x) := by
  intro h
  obtain ⟨c, hc⟩ := hC
  have hcA : c ∉ A := fun h => Finset.disjoint_left.mp hAC h hc
  rcases relocated_cluster_cases tail left right x A C A hx hl hr h with
      h | h | h | h | h
  · exact (Finset.mem_erase.mp (h hx)).1 rfl
  · exact Finset.disjoint_left.mp hAC hx (h hx)
  · apply hcA
    rw [h]
    exact Finset.mem_insert_of_mem hc
  · exact hcA (h (Finset.mem_union_right _ hc))
  · omega

theorem central_missing_allowed (tail : List α) (left : ι → AstralHierarchy.Tree α)
    (right : AstralHierarchy.Tree α) (move : ι → α) (A C : Finset α)
    (hmove : ∀ i, move i ∈ A) (hA : 2 ≤ A.card) (hC : C.Nonempty)
    (hl : ∀ i, leaves (left i) = A.erase (move i)) (hr : leaves right = C)
    (hAC : Disjoint A C) : A ∉ allowedClusters tail left right move := by
  simp only [allowedClusters, Finset.mem_biUnion, Finset.mem_univ, true_and]
  rintro ⟨i, hi⟩
  exact central_missing_input tail (left i) right (move i) A C (hmove i)
    hA hC (hl i) hr hAC hi

/-- Every split-restricted literal binary hierarchy must actually contain one
    of the crossing clusters C∪{x}. Maximality is proved in Hierarchy.lean. -/
theorem candidate_has_crossing (tail : List α) (left : ι → AstralHierarchy.Tree α)
    (right : AstralHierarchy.Tree α) (move : ι → α) (A C : Finset α) (candidate : AstralHierarchy.Tree α)
    (hmove : ∀ i, move i ∈ A) (hA : 2 ≤ A.card) (hC : C.Nonempty)
    (hl : ∀ i, leaves (left i) = A.erase (move i)) (hr : leaves right = C)
    (hAC : Disjoint A C) (hsub : A ⊆ leaves candidate)
    (heligible : ∀ S ∈ clusters candidate, S ∈ allowedClusters tail left right move) :
    ∃ i, insert (move i) C ∈ clusters candidate := by
  have hAn : A.Nonempty := Finset.card_pos.mp (by omega)
  have hmiss := central_missing_allowed tail left right move A C hmove hA hC hl hr hAC
  obtain ⟨S, hS, hcross⟩ := forced_crossing candidate A
    (allowedClusters tail left right move) hAn hsub heligible hmiss
  have hallowed := heligible S hS
  simp only [allowedClusters, Finset.mem_biUnion, Finset.mem_univ, true_and] at hallowed
  obtain ⟨i, hi⟩ := hallowed
  have heq := only_crossing_cluster tail (left i) right (move i) A C S
    (hmove i) (hl i) hr hAC hi hcross
  exact ⟨i, heq ▸ hS⟩

/-- A crossing cluster forces the actual minority quartet, including when d
    is the external root leaf and is absent from every rooted cluster. -/
theorem crossing_displays (candidate : AstralHierarchy.Tree α) (C : Finset α)
    (x y c d : α) (hcut : insert x C ∈ clusters candidate)
    (hc : c ∈ C) (hyx : y ≠ x) (hdx : d ≠ x)
    (hyC : y ∉ C) (hdC : d ∉ C) : Displays candidate x c y d := by
  refine ⟨insert x C, hcut, Or.inl ?_⟩
  exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hc,
    by simp [hyx, hyC], by simp [hdx, hdC]⟩

end AstralRatio
