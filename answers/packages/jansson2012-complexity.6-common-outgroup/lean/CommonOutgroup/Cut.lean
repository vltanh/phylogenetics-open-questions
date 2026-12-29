module

public import CommonOutgroup.Instances
public import CommonOutgroup.Base

@[expose] public section
namespace CommonOutgroup

noncomputable section

open Finset
open scoped Classical

variable {V C : Type*} {a r : ℕ}

theorem mem_shown [Fintype V] {H : Hierarchy V} {x y z : Taxon V} :
    (x, y, z) ∈ shown H ↔ x ≠ y ∧ Displays H x y z := by
  simp [shown, OrientedDisplay]

theorem shown_card [Fintype V] (H : Hierarchy V) :
    (shown H).card = orientedScore H := by
  classical
  exact (Fintype.card_subtype (OrientedDisplay H)).symm

theorem node_inj : Function.Injective (node (V := V) (C := C) (a := a) (r := r)) := by
  intro x y h
  cases x <;> cases y <;> simp [node] at h ⊢
  exact h

theorem marker_ne_node (j : C) (i : Fin r) (x : Option V) :
    (marker j i : Leaf V C a r) ≠ node x := by
  cases x <;> simp [marker, node]

theorem node_ne_anchor (x : Option V) (b : Fin a) :
    (node x : Leaf V C a r) ≠ anchor b := by
  cases x <;> simp [node, anchor]

theorem mem_colors [Fintype C] {G : Graph V C} {S : Finset (Option V)} {j : C} :
    j ∈ colors G S ↔ ∃ u ∈ S, ∃ v ∉ S, G.edge j u v := by
  simp [colors]

theorem laminar_overlap [Fintype V] {H : Hierarchy V} (hh : IsTree H)
    {U W : Finset (Taxon V)} (hu : U ∈ H) (hw : W ∈ H)
    {x : Taxon V} (hxu : x ∈ U) (hxw : x ∈ W) :
    U ⊆ W ∨ W ⊆ U := by
  exact (or_assoc.mpr (hh.2.2 U hu W hw)).resolve_right fun h =>
    False.elim (disjoint_left.mp h hxu hxw)

variable [Fintype V] [Fintype C] {G : Graph V C} {H : Tree V C a r}

theorem demands_proper (G : Graph V C) (a r : ℕ) : Proper (demands G a r) := by
  intro t ht
  rcases (mem_filter.mp ht).2 with ⟨x, rfl | rfl⟩ | ⟨j, u, v, i, he, rfl⟩
  · simp [anchor, node]
  · simp [anchor, node]
  · exact ⟨node_inj.ne (G.ne he), (marker_ne_node _ _ _).symm,
      (marker_ne_node _ _ _).symm⟩

theorem req_anchor (hf : demands G a r ⊆ shown H) (b : Fin a) :
    Displays H none (anchor b) (node (some G.terminal)) := by
  exact (mem_shown.mp (hf (mem_filter.mpr
    ⟨mem_univ _, Or.inl ⟨b, Or.inl rfl⟩⟩))).2

theorem req_edge (hf : demands G a r ⊆ shown H)
    {j : C} {u v : Option V} (he : G.edge j u v) (i : Fin r) :
    Displays H (node u) (node v) (marker j i) := by
  exact (mem_shown.mp (hf (mem_filter.mpr
    ⟨mem_univ _, Or.inr ⟨j, u, v, i, he, rfl⟩⟩))).2

omit [Fintype C] in
theorem mem_extract {x : Option V} :
    x ∈ extract G H ↔ Displays H none (node x) (node (some G.terminal)) := by
  simp [extract]

theorem extract_separates (ha : 0 < a) (hf : demands G a r ⊆ shown H) :
    Separates G (extract G H) := by
  obtain ⟨K, hk, hs, _, ht⟩ := req_anchor hf ⟨0, ha⟩
  exact ⟨mem_extract.mpr ⟨K, hk, hs, hs, ht⟩,
    fun h => (displays_ne_right (mem_extract.mp h)).2 rfl⟩

theorem crossing_display (hh : IsTree H) (hf : demands G a r ⊆ shown H)
    {j : C} (hj : j ∈ colors G (extract G H)) (i : Fin r) (b d : Fin a) :
    Displays H (anchor b) (anchor d) (marker j i) := by
  obtain ⟨u, hu, v, hv, he⟩ := mem_colors.mp hj
  obtain ⟨K, hk, hs, hu', ht⟩ := mem_extract.mp hu
  obtain ⟨Y, hy, huy, hvy, hmy⟩ := req_edge hf he i
  have outside : ∀ U ∈ H, none ∈ U → node (some G.terminal) ∉ U → ¬ Y ⊆ U :=
    fun U hU hsrc ht' sub => hv (mem_extract.mpr ⟨U, hU, hsrc, sub hvy, ht'⟩)
  have hsy := (laminar_overlap hh hk hy hu' huy).resolve_right (outside K hk hs ht) hs
  have includes (x : Fin a) : anchor x ∈ Y := by
    obtain ⟨U, hU, hs', hx, ht'⟩ := req_anchor hf x
    exact (laminar_overlap hh hU hy hs' hsy).resolve_right (outside U hU hs' ht') hx
  exact ⟨Y, hy, includes b, includes d, hmy⟩

theorem anchor_extra (G : Graph V C) (j : C) (i : Fin r) (b d : Fin a) :
    (anchor b, anchor d, marker j i) ∉ demands G a r := by
  intro h
  rcases (mem_filter.mp h).2 with ⟨x, h | h⟩ | ⟨j', u, v, i', _, h⟩
  · simp [anchor] at h
  · simp [anchor] at h
  · exact node_ne_anchor u b (congrArg Prod.fst h).symm

theorem cut_lower [DecidableEq (Triple (Parts V C a r))]
    {P : Finset (Triple (Parts V C a r))} (hP : Excludes P) (hh : IsTree H)
    (hf : demands G a r ⊆ shown H) :
    scale a r * cost G (extract G H) ≤ (shown H \ P).card := by
  let J := colors G (extract G H)
  let X := (univ : Finset (Fin a)).offDiag ×ˢ (J ×ˢ (univ : Finset (Fin r)))
  let f : (Fin a × Fin a) × C × Fin r → Triple (Parts V C a r) :=
    fun p => (anchor p.1.1, anchor p.1.2, marker p.2.1 p.2.2)
  have hX : X.card = scale a r * cost G (extract G H) := by
    simp [X, J, card_product, offDiag_card, scale, cost, Nat.mul_sub_one]
    ring
  rw [← hX]
  apply card_le_card_of_injOn f
  · rintro ⟨⟨b,d⟩,j,i⟩ hx
    obtain ⟨hbd, hji⟩ := mem_product.mp hx
    have hne : b ≠ d := (mem_offDiag.mp hbd).2.2
    exact mem_sdiff.mpr ⟨mem_shown.mpr ⟨by simpa [anchor],
      crossing_display hh hf (mem_product.mp hji).1 i b d⟩, hP j i b d⟩
  · rintro ⟨⟨b,d⟩,j,i⟩ _ ⟨⟨b',d'⟩,j',i'⟩ _ h
    simpa [f, anchor, marker, and_assoc] using h

end

end CommonOutgroup
