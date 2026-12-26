module
public import GuideDegradation.Merging

@[expose] public section
namespace GuideDegradation
open Finset

theorem catTaxa_card (m : ℕ) : (catTaxa m).card = m+2 := by simp [catTaxa]

theorem suffix_card (m j : ℕ) : (suffix m j).card = m+2-j := by
  rw [suffix, Nat.card_Icc]

theorem catChain_card (m : ℕ) : (catChain m).card = m := by
  have hinj : Set.InjOn (suffix m) (Icc 1 m) := by
    intro i hi j hj h
    obtain ⟨hi1,him⟩ := mem_Icc.mp hi
    obtain ⟨hj1,hjm⟩ := mem_Icc.mp hj
    have hii : i ∈ suffix m i := by simp [suffix]; omega
    have hjj : j ∈ suffix m j := by simp [suffix]; omega
    have hij : i ∈ suffix m j := h ▸ hii
    have hji : j ∈ suffix m i := h.symm ▸ hjj
    simp only [suffix, mem_Icc] at hij hji
    omega
  rw [catChain, card_image_of_injOn hinj]
  simp [Nat.card_Icc]

theorem catSingletons_card (m : ℕ) : (catSingletons m).card = m+1 := by
  have hinj : Function.Injective (fun x : ℕ => ({x} : Finset ℕ)) := by
    intro x y h; simpa using h
  rw [catSingletons, card_image_of_injective _ hinj]
  simp [Nat.card_Icc]

theorem cat_disjoint (m : ℕ) : Disjoint (catSingletons m) (catChain m) := by
  apply disjoint_left.mpr
  intro c hc hd
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
  obtain ⟨j,hj,h⟩ := mem_image.mp hd
  have hc := congrArg Finset.card h
  rw [suffix_card, card_singleton] at hc
  have := mem_Icc.mp hj
  omega

theorem catEdges_card (m : ℕ) : (catEdges m).card = 2*m+1 := by
  rw [catEdges, card_union_of_disjoint (cat_disjoint m), catSingletons_card, catChain_card]
  omega

theorem catEdges_good (m : ℕ) : GoodEdges (catTaxa m) 0 (catEdges m) := by
  constructor
  · simp [catTaxa]
  · intro c hc
    rcases mem_union.mp hc with hs | ht
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
      obtain ⟨hi1,him⟩ := mem_Icc.mp hi
      refine ⟨singleton_nonempty _, ?_, ?_⟩
      · intro x hx
        have hxi := mem_singleton.mp hx
        subst x
        simp [catTaxa]; omega
      · simp; omega
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
      obtain ⟨hj1,hjm⟩ := mem_Icc.mp hj
      refine ⟨⟨j, ?_⟩, ?_, ?_⟩
      · simp [suffix]; omega
      · intro x hx
        have hx' := mem_Icc.mp hx
        simp [catTaxa]; omega
      · simp [suffix]; omega

theorem catNear_eq_erase (m : ℕ) : catNear m = (catTaxa m).erase 0 := by
  ext i
  simp only [catNear, suffix, catTaxa, mem_Icc, mem_erase, mem_range]
  omega

theorem catNear_mem {m : ℕ} (hm : 1 ≤ m) : catNear m ∈ catEdges m := by
  apply mem_union.mpr
  apply Or.inr
  exact mem_image.mpr ⟨1, by simp [hm], rfl⟩

theorem catFar_mem (m : ℕ) : catFar m ∈ catEdges m := by
  apply mem_union.mpr
  apply Or.inl
  exact mem_image.mpr ⟨m+1, by simp, rfl⟩

theorem catEdges_hierarchy {m : ℕ} (hm : 1 ≤ m) :
    Hierarchy (catTaxa m) 0 (catEdges m) := by
  refine ⟨catEdges_good m, ?_, ?_, ?_⟩
  · simpa [catNear_eq_erase] using catNear_mem hm
  · intro x hx hne
    have hx' : x < m+2 := mem_range.mp hx
    exact mem_union.mpr (Or.inl (mem_image.mpr ⟨x, by simp; omega, rfl⟩))
  · intro c hc d hd
    rcases mem_union.mp hc with hc | hc
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
      by_cases h : i ∈ d
      · exact Or.inl (singleton_subset_iff.mpr h)
      · exact Or.inr (Or.inr (disjoint_singleton_left.mpr h))
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
      rcases mem_union.mp hd with hd | hd
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
        by_cases h : j ∈ suffix m i
        · exact Or.inr (Or.inl (singleton_subset_iff.mpr h))
        · exact Or.inr (Or.inr (disjoint_singleton_right.mpr h))
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
        rcases le_total i j with h | h
        · apply Or.inr; apply Or.inl
          intro x hx
          have hx' := mem_Icc.mp hx
          exact mem_Icc.mpr ⟨h.trans hx'.1, hx'.2⟩
        · apply Or.inl
          intro x hx
          have hx' := mem_Icc.mp hx
          exact mem_Icc.mpr ⟨h.trans hx'.1, hx'.2⟩

theorem cat_edges_subset_near (m : ℕ) (c : Finset ℕ) (hc : c ∈ catEdges m) :
    c ⊆ catNear m := by
  have hg := (catEdges_good m).2 c hc
  rw [catNear_eq_erase]
  intro x hx
  exact mem_erase.mpr ⟨fun h => hg.2.2 (h ▸ hx), hg.2.1 hx⟩

theorem catNear_ancestors (m : ℕ) : ancestors (catEdges m) (catNear m) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨hcE,hlt⟩ := mem_filter.mp hc
  exact (not_lt_of_ge (cat_edges_subset_near m c hcE)) hlt

theorem catFar_ancestors (m : ℕ) : ancestors (catEdges m) (catFar m) = catChain m := by
  ext c
  constructor
  · intro h
    obtain ⟨hc,hlt⟩ := mem_filter.mp h
    rcases mem_union.mp hc with hs | ht
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
      have hcard := card_lt_card hlt
      simp [catFar] at hcard
    · exact ht
  · intro hc
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hc
    obtain ⟨hj1,hjm⟩ := mem_Icc.mp hj
    refine mem_filter.mpr ⟨mem_union.mpr (Or.inr (mem_image.mpr ⟨j,mem_Icc.mpr ⟨hj1,hjm⟩,rfl⟩)), ?_⟩
    apply ssubset_iff_subset_ne.mpr
    constructor
    · intro x hx
      have hx' : x = m+1 := mem_singleton.mp hx
      subst x
      simp [suffix]; omega
    · intro h
      have hc := congrArg Finset.card h
      rw [suffix_card] at hc
      simp only [catFar, card_singleton] at hc
      omega

/-- Moving the attachment from one end of an arbitrary-size caterpillar to
the other loses exactly `m` splits. -/
theorem caterpillar_distance {m : ℕ} (hm : 1 ≤ m) :
    edgeLoss (catEdges m) (catNear m) (catFar m) = m := by
  rw [edgeLoss_formula (catNear_mem hm) (catFar_mem m),
    catNear_ancestors, catFar_ancestors]
  have hcomp : catNear m ⊆ catFar m ∨ catFar m ⊆ catNear m :=
    Or.inr (cat_edges_subset_near m _ (catFar_mem m))
  simp [hcomp, catChain_card]

/-- The universal two-block upper bound is attained for every pair of block
sizes at least three. -/
theorem sharp_degradation {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    loss
      (merge (catTaxa m) (catTaxa r) (catEdges m) (catEdges r) (catFar m) (catFar r))
      (merge (catTaxa m) (catTaxa r) (catEdges m) (catEdges r) (catNear m) (catNear r))
      = m+r := by
  rw [attachment_distance (catEdges_good m) (catEdges_good r)
    (catNear_mem hm) (catFar_mem m) (catNear_mem hr) (catFar_mem r),
    caterpillar_distance hm, caterpillar_distance hr]

end GuideDegradation
