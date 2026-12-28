module

public import FullTreeClosure.Tree

set_option autoImplicit false

@[expose] public section

namespace FullTreeClosureDraft.Proof
open Finset Relation

variable {X : Type*} [Fintype X] [DecidableEq X]

variable {q p r : Label X} {A : Finset (Comparison X)}

lemma pair_law (h : q.val.card = 2) (p : Label X) :
    LeastCluster (PairClusters q) p (if p = q then univ else p.val) := by
  by_cases e : p = q
  · subst p
    rw [ite_eq_left rfl]
    refine ⟨mem_insert_self _ _,subset_univ _,?_⟩
    intro t ht k
    rcases mem_insert.mp ht with a|a
    · rw [a]
    rcases (mem_filter.mp a).2 with j|⟨j,ne⟩
    · have := card_le_card k
      omega
    exact (ne (eq_of_subset_of_card_le k (j.trans h.symm).le).symm).elim
  rw [ite_eq_right e]
  refine ⟨mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,?_⟩),Subset.rfl,fun _ _ k => k⟩
  exact (size_label _).imp_right (fun t => ⟨t,mt Subtype.ext e⟩)

noncomputable def panel (h : q.val.card = 2) : Layout (PairClusters q) where
  span p := if p = q then univ else p.val
  sing x := mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,.inl (card_singleton x)⟩)
  law := pair_law h

def others (q : Label X) := (pairs X).erase q

lemma others_mem : p ∈ others q ↔ p ≠ q ∧ p.val.card = 2 := by
  simp [others,pairs]

lemma others_card (h : q.val.card = 2) :
    (others q).card = (Fintype.card X).choose 2 - 1 := by
  rw [others,card_erase_of_mem (pairs_mem.mpr h),pair_cardinality]

lemma incomparable (h : q.val.card = 2) (a : p ∈ others q) (b : r ∈ others q)
    (e : (panel h).profile.rel p r) : p = r := by
  have k := e.2.2
  change p.val ⊆ if r = q then univ else r.val at k
  rw [ite_eq_right (others_mem.mp b).1] at k
  exact Subtype.ext (eq_of_subset_of_card_le k
    ((others_mem.mp b).2.trans (others_mem.mp a).2.symm).le)

/-- `thm:network` An arc can account for at most one proper pair cluster. -/
theorem pair_cluster_generator_lower_bound
    (rootPair : Label X) (_hn : 3 ≤ Fintype.card X) (hp : rootPair.val.card = 2)
    (arcs : Finset (Comparison X))
    (hc : SameClosure (PairClusters rootPair) arcs) :
    (Fintype.card X).choose 2 - 1 ≤ arcs.card := by
  let E := others rootPair
  let account := fun a : Comparison X => if a.1 ∈ E then a.1 else a.2
  have g := (panel hp).same_iff.mp hc
  have sub : E ⊆ arcs.image account := by
    intro p h
    rcases support_pair ((panel hp).incident hc p) (others_mem.mp h).2 with ⟨q,e⟩|⟨q,e⟩
    · exact mem_image.mpr ⟨_,e,ite_eq_left h⟩
    refine mem_image.mpr ⟨_,e,?_⟩
    by_cases j : q ∈ E
    · exact (ite_eq_left j).trans (incomparable hp j h (same_restricted g _ _ e))
    exact ite_eq_right j
  rw [←others_card hp]
  exact (card_le_card sub).trans card_image_le

def panelArcs (q : Label X) : Finset (Comparison X) := (others q).image fun p => (p,q)

lemma arc_panel : Raw (panelArcs q) p r ↔ p ∈ others q ∧ r = q := by
  constructor
  · intro k
    obtain ⟨u,h,j⟩ := mem_image.mp k
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj j
    exact ⟨h,rfl⟩
  rintro ⟨h,rfl⟩
  exact mem_image_of_mem _ h

lemma panel_arcs_faithful (n : 3 ≤ Fintype.card X) (h : q.val.card = 2) :
    Faithful (panel h).profile.rel (panelArcs q) := by
  apply strict_faithful
  intro a b e
  obtain ⟨k,j⟩ := arc_panel.mp e
  subst b
  refine ⟨⟨trivial,trivial,?_⟩,?_⟩
  · change a.val ⊆ if q = q then univ else q.val
    rw [ite_eq_left rfl]
    exact subset_univ _
  intro u
  have t := rel_sub u
  change (if q = q then univ else q.val) ⊆ if a = q then univ else a.val at t
  rw [ite_eq_left rfl,ite_eq_right (others_mem.mp k).1] at t
  have m := card_le_card t
  rw [card_univ,(others_mem.mp k).2] at m
  omega

lemma panel_support (n : 3 ≤ Fintype.card X) (h : q.val.card = 2) (p : Label X) :
    Supported (panelArcs q) p := by
  rcases size_label p with a|a
  · exact .inl a
  by_cases b : p = q
  · subst p
    have t : 0 < (others q).card := by
      rw [others_card h]
      have m := Nat.choose_le_choose 2 n
      norm_num at m
      omega
    obtain ⟨_,k⟩ := card_pos.mp t
    exact (raw_support (arc_panel.mpr ⟨k,rfl⟩)).2
  exact (raw_support (arc_panel.mpr ⟨others_mem.mpr ⟨b,a⟩,rfl⟩)).1

lemma panel_seen (n : 3 ≤ Fintype.card X) (h : q.val.card = 2) (p : Label X)
    (x : X) (hx : x ∈ (panel h).span p) : Seen (Plus (panelArcs q)) x p := by
  by_cases k : x ∈ p.val
  · exact seen_self (panel_support n h p) k
  by_cases j : p = q
  · subst p
    obtain ⟨y,m⟩ := has_point q
    have ne : x ≠ y := by rintro rfl;exact k m
    have l : x ∈ (edgeLabel x y).val := edge_mem.mpr (.inl rfl)
    have b : edgeLabel x y ∈ others q :=
      others_mem.mpr ⟨fun u => k (u ▸ l),card_pair ne⟩
    exact ⟨_,plus_raw (arc_panel.mpr ⟨b,rfl⟩),l⟩
  change x ∈ (if p = q then univ else p.val) at hx
  rw [ite_eq_right j] at hx
  contradiction

/-- `thm:network` Direct every proper pair cluster to the exceptional pair. -/
theorem pair_cluster_generator_exists
    (rootPair : Label X) (hn : 3 ≤ Fintype.card X) (hp : rootPair.val.card = 2) :
    ∃ arcs : Finset (Comparison X),
      Realizes (PairClusters rootPair) arcs ∧ SameClosure (PairClusters rootPair) arcs ∧
        arcs.card = (Fintype.card X).choose 2 - 1 := by
  have k := panel_arcs_faithful hn hp
  refine ⟨panelArcs rootPair,(panel hp).realizes_iff.mpr k,(panel hp).same_iff.mpr ?_,?_⟩
  · exact (panel hp).same (fun _ _ e => (k _ _ e).1) (panel_support hn hp)
      (panel_seen hn hp)
  rw [←others_card hp,panelArcs]
  exact card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e)

/-- `thm:network` The pair-cluster example is a full network order with this minimum. -/
theorem pair_minimum (rootPair : Label X) (hn : 3 ≤ Fintype.card X)
    (hp : rootPair.val.card = 2) :
    NetworkOrder (Full (PairClusters rootPair)) ∧
    Minimum (Full (PairClusters rootPair)) ((Fintype.card X).choose 2 - 1) := by
  have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  exact layout_minimum (panel hp) (pair_cluster_generator_lower_bound rootPair hn hp)
    (pair_cluster_generator_exists rootPair hn hp)

end FullTreeClosureDraft.Proof
