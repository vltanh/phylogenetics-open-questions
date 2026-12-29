module

public import CommonOutgroup.Ratio
public import CommonOutgroup.Main

@[expose] public section
namespace CommonOutgroup

noncomputable section

open Finset

open Relation
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset (Taxon V)}
    {x y : Taxon V} {H : Hierarchy V}

theorem mem_listed {t : Triple V} : t ∈ listed G ↔ InputDisplay G t := by
  simp [listed]

theorem listed_iff : listed G ⊆ shown H ↔ Fits G H := by
  constructor
  · exact fun h u v he => (mem_shown.mp (h (mem_listed.mpr ⟨u,v,he,rfl⟩))).2
  · intro hf t ht
    obtain ⟨u,v,he,rfl⟩ := mem_listed.mp ht
    exact mem_shown.mpr ⟨(Option.some_injective V).ne (G.ne_of_adj he),hf u v he⟩

theorem listed_card (G : SimpleGraph V) : (listed G).card = orientedInputSize G := by
  classical
  let X := (univ : Finset (V × V)).filter (fun p => G.Adj p.1 p.2)
  let f : V × V → Triple V := fun p => (some p.1,some p.2,none)
  have h : listed G = X.image f := by
    ext t
    rw [mem_listed]
    constructor
    · rintro ⟨u,v,he,rfl⟩
      exact mem_image.mpr ⟨(u,v),mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩
    · intro ht
      obtain ⟨⟨u,v⟩,he,rfl⟩ := mem_image.mp ht
      exact ⟨u,v,(mem_filter.mp he).2,rfl⟩
  rw [h,card_image_of_injective _ (by rintro ⟨u,v⟩ ⟨a,b⟩ e; simpa [f] using e)]
  exact (Fintype.card_subtype (fun p : V × V => G.Adj p.1 p.2)).symm

theorem shown_twice (H : Hierarchy V) : (shown H).card = 2 * score H := by
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  rw [shown_card, oriented_score_twice_sorted, score_eq_sorted]

theorem listed_twice (G : SimpleGraph V) : (listed G).card = 2 * inputSize G := by
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  rw [listed_card, oriented_input_twice_sorted, input_size_eq_sorted]

theorem listed_extra [DecidableEq V] (hf : Fits G H) :
    (shown H \ listed G).card = 2 * extraScore G H := by
  rw [card_sdiff_of_subset (listed_iff.mpr hf), shown_twice, listed_twice, extraScore,
    Nat.mul_sub_left_distrib]

theorem link_edge (h : Link (listed G) S x y) :
    none ∈ S ∧ ∃ u v, x = some u ∧ y = some v ∧ G.Adj u v := by
  obtain ⟨_,_,z,hz,ht⟩ := h
  rcases ht with h | h
  · obtain ⟨u,v,he,e⟩ := mem_listed.mp h
    cases e
    exact ⟨hz,u,v,rfl,rfl,he⟩
  · obtain ⟨u,v,he,e⟩ := mem_listed.mp h
    cases e
    exact ⟨hz,v,u,rfl,rfl,G.adj_symm he⟩

theorem root_path {u : V} (h : ReflTransGen (Link (listed G) univ) (some u) y) :
    ∃ v, y = some v ∧ Reach G u v := by
  induction h with
  | refl => exact ⟨u,rfl,.refl⟩
  | tail _ he ih =>
    obtain ⟨v,rfl,hv⟩ := ih
    obtain ⟨_,a,b,e,rfl,hab⟩ := link_edge he
    cases e
    exact ⟨b,rfl,hv.tail hab⟩

theorem lifted_path {u v : V} (h : Reach G u v) :
    ReflTransGen (Link (listed G) univ) (some u) (some v) := by
  induction h with
  | refl => exact .refl
  | tail _ he ih =>
    exact ih.tail ⟨mem_univ _,mem_univ _,none,mem_univ _,
      .inl (mem_listed.mpr ⟨_,_,he,rfl⟩)⟩

variable [DecidableEq V]

theorem root_piece (G : SimpleGraph V) (u : V) :
    piece (listed G) univ (some u) = component G u := by
  classical
  ext y
  rw [mem_piece]
  constructor
  · intro h
    obtain ⟨v,rfl,hv⟩ := root_path h.2
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩,rfl⟩
  · intro h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact ⟨mem_univ _,lifted_path (mem_filter.mp hv).2⟩

omit [DecidableEq V] in
theorem big_child {T : Finset (Taxon V)} (h : Child (listed G) S T) (ht : 2 ≤ T.card) :
    none ∈ S ∧ none ∉ T ∧ ∃ u, T = piece (listed G) S (some u) := by
  obtain ⟨x,_,rfl⟩ := h
  obtain ⟨y,hy,hne⟩ := exists_mem_ne ht x
  obtain ⟨z,hz,_⟩ := (mem_piece.mp hy).2.cases_head.resolve_left hne.symm
  obtain ⟨hs,u,_,rfl,_⟩ := link_edge hz
  refine ⟨hs,?_,u,rfl⟩
  intro h₀
  obtain ⟨w,_,hw⟩ := (mem_piece.mp h₀).2.cases_tail.resolve_left (by simp)
  obtain ⟨_,_,_,_,e,_⟩ := link_edge hw
  contradiction

theorem common_run (hG : Covered G) (hv : 1 ≤ Fintype.card V) : runBUILD (listed G) = buildHierarchy G := by
  classical
  ext T
  rw [mem_run,buildHierarchy,mem_insert,mem_image]
  constructor
  · rintro ⟨ht,hd⟩
    rcases hd.cases_tail with e | ⟨S,hS,hs⟩
    · exact .inl e
    obtain ⟨hn,_,u,e⟩ := big_child hs ht
    rcases hS.cases_tail with h | ⟨U,_,hU⟩
    · subst S
      exact .inr ⟨u,mem_univ _, (root_piece G u).symm.trans e.symm⟩
    · exact False.elim ((big_child hU (ht.trans (card_le_card (child_subset hs)))).2.1 hn)
  · rintro (rfl | ⟨u,_,rfl⟩)
    · exact ⟨by simpa, .refl⟩
    · obtain ⟨v,hev⟩ := hG u
      rw [← root_piece]
      exact ⟨one_lt_card.mpr ⟨some u,mem_piece.mpr ⟨mem_univ _,.refl⟩,some v,
        mem_piece.mpr ⟨mem_univ _,lifted_path (.single hev)⟩,
        (Option.some_injective V).ne (G.ne_of_adj hev)⟩,.single ⟨_,mem_univ _,rfl⟩⟩

omit [Fintype V] [DecidableEq V] in
theorem sharp_build {s : ℕ} (hs : 2 ≤ s) :
    let R := listed (denseGraph s)
    let H := canonical (V := TwoBlocks s)
    let B := runBUILD R
    IsTree H ∧ R ⊆ shown H ∧
    0 < (shown H \ R).card ∧
    (∀ K, R ⊆ shown K → (shown H \ R).card ≤ (shown K \ R).card) ∧
    2 * (shown B \ R).card =
      max 2 (Fintype.card (Taxon (TwoBlocks s)) - 3) * (shown H \ R).card := by
  dsimp only
  have hc : 2 ≤ Fintype.card (TwoBlocks s) := by
    simp [TwoBlocks]
    omega
  have hh := canonical_fits (denseGraph s)
  have hg := dense_covered hs
  rw [common_run hg (by omega), listed_extra hh, listed_extra (dense_build_score hs).2.1]
  refine ⟨canonical_tree hc,listed_iff.mpr hh,?_,?_,?_⟩
  · rw [(dense_extra_scores hs).1]
    positivity
  · intro K hf
    have hK := listed_iff.mp hf
    rw [listed_extra hK]
    exact Nat.mul_le_mul_left _ (common_outgroup_extra_optimum _ hg K hK).2
  · have eq : max 2 (Fintype.card (Taxon (TwoBlocks s)) - 3) = 2 * (s - 1) := by
      simp [Taxon,TwoBlocks]
      omega
    rw [eq,dense_extra_ratio hs]
    ring

end

end CommonOutgroup
