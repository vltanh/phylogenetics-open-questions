module

public import BlobIsomorphism.EncodeDefs
public import BlobIsomorphism.Core
public import BlobIsomorphism.Glue

set_option autoImplicit false

@[expose] public section

namespace BlobIsomorphismProof

open BlobIsomorphism

variable {V W C : Type} {G : Table V C} {H : Table W C}

def dartMap (e : Iso G H) : Dart G ≃ Dart H := by
  refine (e.val.prodCongr e.val).subtypeEquiv ?_
  rintro ⟨x, y⟩
  change (x ≠ y ∧ Adj G x y) ↔ (e.val x ≠ e.val y ∧ Adj H (e.val x) (e.val y))
  rw [e.val.injective.ne_iff, Adj, Adj, e.property.2, e.property.2 y]

def liftMap (e : Iso G H) : PaintedIso G H := by
  refine ⟨e.val.sumCongr (dartMap e), ?_, ?_⟩
  · rintro (x | d)
    · change Sum.inl (G.label x, G.edge x x) = Sum.inl (H.label (e.val x), H.edge (e.val x) (e.val x))
      rw [e.property.1, e.property.2]
    · exact congrArg Sum.inr (e.property.2 _ _)
  · rintro (x | d) (y | t)
    · exact Iff.rfl
    · exact e.val.injective.eq_iff.symm
    · exact e.val.injective.eq_iff.symm
    · exact and_congr e.val.injective.eq_iff.symm e.val.injective.eq_iff.symm

private lemma lift_injective : Function.Injective (liftMap (G := G) (H := H)) := by
  intro e f he
  apply Subtype.ext
  apply Equiv.ext
  intro x
  exact Sum.inl.inj (congrArg (fun i : PaintedIso G H => i.val (.inl x)) he)

def invertPaint (e : PaintedIso G H) : PaintedIso H G := by
  refine ⟨e.val.symm, ?_, ?_⟩
  · intro y
    rw [e.property.1, e.val.apply_symm_apply]
  · intro u v
    rw [e.property.2, e.val.apply_symm_apply, e.val.apply_symm_apply]

private lemma maps_vertices (e : PaintedIso G H) (x : V) :
    ∃ y : W, e.val (.inl x) = .inl y := by
  have h := e.property.1 (.inl x)
  cases he : e.val (.inl x) with
  | inl y => exact ⟨y, rfl⟩
  | inr d => rw [he] at h; contradiction

private lemma maps_darts (e : PaintedIso G H) (d : Dart G) :
    ∃ t : Dart H, e.val (.inr d) = .inr t := by
  have h := e.property.1 (.inr d)
  cases he : e.val (.inr d) with
  | inr t => exact ⟨t, rfl⟩
  | inl y => rw [he] at h; contradiction

private lemma dart_ends (e : PaintedIso G H) {f : V → W}
    (hf : ∀ x, e.val (.inl x) = .inl (f x)) (d : Dart G) (t : Dart H)
    (ht : e.val (.inr d) = .inr t) : t.val = (f d.val.1, f d.val.2) := by
  have left (d : Dart G) (t : Dart H) (h : e.val (.inr d) = .inr t) :
      t.val.1 = f d.val.1 := by
    have ht' := (e.property.2 (.inr d) (.inl d.val.1)).mp rfl
    rwa [h, hf] at ht'
  let r : Dart G := ⟨(d.val.2, d.val.1), d.property.1.symm, adj_swap d.property.2⟩
  obtain ⟨t', ht'⟩ := maps_darts e r
  have hm := (e.property.2 (.inr d) (.inr r)).mp ⟨rfl, rfl⟩
  rw [ht, ht'] at hm
  exact Prod.ext (left d t ht) (hm.2.trans (left r t' ht'))

private lemma present_entry (e : PaintedIso G H) {f : V → W}
    (hf : ∀ x, e.val (.inl x) = .inl (f x)) (x y : V) (h : G.edge x y ≠ (0, 0)) :
    G.edge x y = H.edge (f x) (f y) := by
  by_cases hx : x = y
  · subst y
    have hh := e.property.1 (.inl x)
    rw [hf] at hh
    exact (Prod.mk.inj (Sum.inl.inj hh)).2
  let d : Dart G := ⟨(x, y), hx, Or.inl h⟩
  obtain ⟨t, ht⟩ := maps_darts e d
  have h' := e.property.1 (.inr d)
  rw [ht] at h'
  change Sum.inr (G.edge x y) = Sum.inr (H.edge t.val.1 t.val.2) at h'
  rw [dart_ends e hf d t ht] at h'
  exact Sum.inr.inj h'

private lemma lift_surjective : Function.Surjective (liftMap (G := G) (H := H)) := by
  intro e
  choose f hf using maps_vertices e
  have hinj : Function.Injective f := by
    intro x y he
    apply Sum.inl.inj (β := Dart G)
    apply e.val.injective
    rw [hf, hf, he]
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := maps_vertices (invertPaint e) y
    have he : e.val.symm (.inl y) = .inl x := hx
    exact ⟨x, Sum.inl.inj ((hf x).symm.trans ((congrArg e.val he.symm).trans
      (e.val.apply_symm_apply _)))⟩
  let q := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have hq (y : W) : (invertPaint e).val (.inl y) = .inl (q.symm y) := by
    apply e.val.injective
    change e.val (e.val.symm (.inl y)) = _
    rw [e.val.apply_symm_apply, hf]
    exact congrArg Sum.inl (q.apply_symm_apply y).symm
  have hl (x : V) : G.label x = H.label (q x) := by
    have h := e.property.1 (.inl x)
    rw [hf] at h
    exact (Prod.mk.inj (Sum.inl.inj h)).1
  have hw (x y : V) : G.edge x y = H.edge (q x) (q y) := by
    by_cases h : G.edge x y = (0, 0)
    · by_cases h' : H.edge (q x) (q y) = (0, 0)
      · exact h.trans h'.symm
      · simpa using (present_entry (invertPaint e) hq _ _ h').symm
    · exact present_entry e hf x y h
  refine ⟨⟨q, hl, hw⟩, ?_⟩
  apply Subtype.ext
  apply Equiv.ext
  rintro (x | d)
  · exact (hf x).symm
  · obtain ⟨t, ht⟩ := maps_darts e d
    rw [ht]
    exact congrArg Sum.inr (Subtype.ext (dart_ends e hf d t ht).symm)

/-- Each support pair contributes a uniquely determined pair of incidence vertices. -/
theorem painted_bijection {V W C : Type} (G : Table V C) (H : Table W C) :
    Nonempty (Iso G H ≃ PaintedIso G H) := by
  exact ⟨Equiv.ofBijective liftMap ⟨lift_injective, lift_surjective⟩⟩

/-- The simple comparison with its fixed table test preserves every vertex map. -/
theorem simple_reduction {V W C : Type} {G : Table V C} {H : Table W C} {p : C → Prop}
    (hg : Locked G p) (hh : Locked H p) : Nonempty (Iso G H ≃ SimpleMatch G H p) := by
  obtain ⟨f⟩ := core_bijection hg hh
  obtain ⟨e⟩ := painted_bijection (core G p) (core H p)
  exact ⟨f.trans (e.subtypeEquiv (fun _ => Iff.rfl))⟩

/-- A single product of coloured simple-graph tests for the original networks. -/
theorem network_reduction {V W : Type} [Finite V] [Finite W]
    {G : Network V} {H : Network W} {a : V} {b : W}
    (hg : Proper G a) (hh : Proper H b) :
    Nonempty (Iso G H) ↔ ∀ i, Nonempty (BlobMatch G H a b i) := by
  rw [graph_correspondence hg hh]
  apply forall_congr'
  intro i
  obtain ⟨e⟩ := simple_reduction (marked_locked hg i.val) (marked_locked hh i.val)
  exact e.nonempty_congr

/-- The factored count can use the same coloured simple graphs. -/
theorem network_count {V W : Type} [Finite V] [Finite W]
    {G : Network V} {H : Network W} {a : V} {b : W}
    [Fintype (Positions G H a b)] (hg : Proper G a) (hh : Proper H b) :
    Nat.card (Iso G H) = ∏ i, Nat.card (BlobMatch G H a b i) := by
  rw [graph_count hg hh]
  apply Finset.prod_congr rfl
  intro i _
  exact Nat.card_congr (Classical.choice
    (simple_reduction (marked_locked hg i.val) (marked_locked hh i.val)))

end BlobIsomorphismProof
