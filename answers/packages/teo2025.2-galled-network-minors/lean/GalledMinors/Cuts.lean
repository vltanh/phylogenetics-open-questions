module

public import GalledMinors.CutDefs

@[expose] public section
namespace GalledMinors

noncomputable section

theorem root_not_hybrid {V : Type} (A : V → V → Prop) (o : V)
    (h : BinaryNetwork A o) : ¬Hybrid A o := by
  rintro ⟨p,q,_,hp⟩
  exact h.root_in p ((hp p).mpr (Or.inl rfl))

theorem two_parents {V : Type} (A : V → V → Prop) (o : V)
    (h : BinaryNetwork A o) (u v y : V) (hu : A u y) (hv : A v y) (hne : u ≠ v) :
    Hybrid A y := by
  have hy : y ≠ o := by intro he; subst y; exact h.root_in u hu
  rcases h.other_degrees y hy with h'|h'
  · obtain ⟨p,hp⟩ := h'.1
    exact False.elim (hne (((hp u).mp hu).trans ((hp v).mp hv).symm))
  · exact h'.1

theorem hybrid_child {V : Type} (A : V → V → Prop) (o : V) (h : BinaryNetwork A o)
    (r : V) (hr : Hybrid A r) : One A r := by
  have hn : r ≠ o := by intro he; subst r; exact root_not_hybrid A o h hr
  rcases h.other_degrees r hn with h'|h'
  · obtain ⟨p,hp⟩ := h'.1
    obtain ⟨x,y,hne,he⟩ := hr
    exact False.elim (hne (((hp x).mp ((he x).mpr (Or.inl rfl))).trans
      ((hp y).mp ((he y).mpr (Or.inr rfl))).symm))
  · exact h'.2

theorem binary_bicombining {V : Type} (A : V → V → Prop) (o : V)
    (h : BinaryNetwork A o) : Bicombining A o := by
  exact ⟨h.acyclic,h.reachable,h.root_in,two_parents _ _ h,hybrid_child _ _ h⟩

theorem outside_parent {V : Type} (A : V → V → Prop) (o : V)
    (h : Bicombining A o) (r p : V) (ha : A p r) : ¬Down A r p := by
  intro hv
  exact h.acyclic r (Relation.TransGen.tail' hv ha)

theorem mismatch_hybrid {V : Type} (A : V → V → Prop) (o : V)
    (h : Bicombining A o) (r x y : V) (ha : A x y) (hn : y ≠ r)
    (hx : ¬ Down A r x) (hy : Down A r y) :
    Hybrid A y ∧ ∃ z, Down A r z ∧ A z y ∧ x ≠ z := by
  rcases Relation.ReflTransGen.cases_tail hy with hy'|⟨z,hz,hzy⟩
  · exact False.elim (hn hy')
  have hne : x ≠ z := by intro he; subst x; exact hx hz
  exact ⟨h.binary_parents x z y ha hzy hne,z,hz,hzy,hne⟩

theorem tree_edge_side {V : Type} (A : V → V → Prop) (o : V)
    (h : Bicombining A o) (r : V) (hr : Hybrid A r) (x y : V)
    (ha : A x y) (ht : ¬ Hybrid A y) : Down A r x ↔ Down A r y := by
  refine ⟨fun hx => Relation.ReflTransGen.tail hx ha,?_⟩
  intro hy
  by_contra hx
  have hn : y ≠ r := by intro he; subst y; exact ht hr
  exact ht (mismatch_hybrid A o h r x y ha hn hx hy).1

theorem tree_walk_side {V : Type} (A : V → V → Prop) (o : V)
    (h : Bicombining A o) (r : V) (hr : Hybrid A r) (v x y : V)
    (ha : Relation.ReflTransGen (TreeEdgeAvoid A v) x y) :
    Down A r x ↔ Down A r y := by
  induction ha with
  | refl => rfl
  | @tail u w _ hw ih =>
    rcases hw.2.2 with ⟨ha,ht⟩|⟨ha,ht⟩
    · exact ih.trans (tree_edge_side A o h r hr u w ha ht)
    · exact ih.trans (tree_edge_side A o h r hr w u ha ht).symm

theorem galled_cuts {V : Type} (A : V → V → Prop) (o : V)
    (h : Bicombining A o) (hg : Galled A) : ClosedCuts A := by
  intro r hr x y ha hn
  refine ⟨fun hx => Relation.ReflTransGen.tail hx ha,?_⟩
  intro hy
  by_contra hx
  obtain ⟨hv,z,hz,hzy,hne⟩ := mismatch_hybrid A o h r x y ha hn hx hy
  exact hx ((tree_walk_side A o h r hr y x z (hg y hv x z ha hzy hne)).mpr hz)

theorem root_path_outside {V : Type} (A : V → V → Prop) (o r x : V)
    (h : Relation.ReflTransGen A o x) (hx : ¬Down A r x) :
    Relation.ReflTransGen (fun u v => ¬Down A r u ∧ ¬Down A r v ∧ A u v) o x := by
  induction h with
  | refl => exact .refl
  | @tail u v _ huv ih =>
    have hn : ¬ Down A r u := fun hu => hx (Relation.ReflTransGen.tail hu huv)
    exact (ih hn).tail ⟨hn,hx,huv⟩

theorem touches_inside {V : Type} (R : V → V → Prop) (P : V → Prop)
    (h : ∀ x y, R x y → P x ∧ P y) (x : V) (hx : touches R x) : P x := by
  obtain ⟨y,hy⟩ := hx
  exact Or.elim hy (fun h' => (h _ _ h').1) (fun h' => (h _ _ h').2)

theorem mismatch_blob {V : Type} (A : V → V → Prop) (o : V)
    (h : Bicombining A o) (r : V) (hr : Hybrid A r) (x y : V)
    (ha : A x y) (hn : y ≠ r) (hx : ¬Down A r x) (hy : Down A r y) :
    SameBlob A r y := by
  let D := Down A r
  let P (u : V) := ¬D u ∨ u = r ∨ u = y
  let R (u v : V) := D u ∧ D v ∧ A u v
  let S (u v : V) := P u ∧ P v ∧ (¬D u ∨ ¬D v) ∧ Undirected A u v
  have h₁ : Relation.ReflTransGen R r y := by
    have aux (v : V) (hv : Down A r v) : Relation.ReflTransGen R r v := by
      induction hv with
      | refl => exact .refl
      | @tail u v hu huv ih => exact ih.tail ⟨hu,hu.tail huv,huv⟩
    exact aux y hy
  have hout (v : V) (hv : ¬ D v) : Relation.ReflTransGen S o v :=
    Relation.ReflTransGen.mono
      (fun _ _ h' => ⟨Or.inl h'.1,Or.inl h'.2.1,Or.inl h'.1,Or.inl h'.2.2⟩)
      _ _ (root_path_outside A o r v (h.reachable v) hv)
  have hsym (u v : V) (hu : S u v) : S v u :=
    ⟨hu.2.1,hu.1,hu.2.2.1.symm,hu.2.2.2.symm⟩
  obtain ⟨p,q,_,hp⟩ := hr
  have hpr : A p r := (hp p).mpr (Or.inl rfl)
  have hpo := outside_parent A o h r p hpr
  have h₂ : Relation.ReflTransGen S r y := by
    have hop := hout p hpo
    have hpr' : S p r := ⟨Or.inl hpo,Or.inr (Or.inl rfl),Or.inl hpo,Or.inl hpr⟩
    have hxy : S x y := ⟨Or.inl hx,Or.inr (Or.inr rfl),Or.inl hx,Or.inl ha⟩
    let _ : Std.Symm S := ⟨hsym⟩
    exact (Std.Symm.symm _ _ (hop.tail hpr')).trans ((hout x hx).tail hxy)
  refine ⟨hn.symm,R,S,fun _ _ hu => Or.inl hu.2.2,fun _ _ hu => hu.2.2.2,h₁,h₂,?_,?_⟩
  · intro u hu hv
    have hd := touches_inside R D (fun _ _ h' => ⟨h'.1,h'.2.1⟩) u hu
    exact (touches_inside S P (fun _ _ h' => ⟨h'.1,h'.2.1⟩) u hv).resolve_left
      (not_not_intro hd)
  · intro u v h'
    exact ⟨fun he => he.2.2.1.elim (fun f => f h'.1) (fun f => f h'.2.1),
      fun he => he.2.2.1.elim (fun f => f h'.2.1) (fun f => f h'.1)⟩

theorem blob_cuts {V : Type} (A : V → V → Prop) (o : V)
    (h : Bicombining A o) (hg : BlobGalled A) : ClosedCuts A := by
  intro r hr x y ha hn
  refine ⟨fun hx => Relation.ReflTransGen.tail hx ha,?_⟩
  intro hy
  by_contra hx
  have hv := (mismatch_hybrid A o h r x y ha hn hx hy).1
  have hpath := (Relation.reflTransGen_iff_eq_or_transGen.mp hy).resolve_left hn
  exact hg r y hr hv hpath (mismatch_blob A o h r hr x y ha hn hx hy)

theorem child_cut {V : Type} (A : V → V → Prop) (o : V) (h : Bicombining A o)
    (hc : ClosedCuts A) (r : V) (hr : Hybrid A r) (c : V)
    (hu : ∀ x, A r x ↔ x = c) (x y : V) (hxy : Undirected A x y)
    (hx : ¬ (Down A r x ∧ x ≠ r)) (hy : Down A r y ∧ y ≠ r) :
    x = r ∧ y = c := by
  rcases hxy with ha|ha
  · have hd := (hc r hr x y ha hy.2).mpr hy.1
    have hx' : x = r := by by_contra hn; exact hx ⟨hd,hn⟩
    subst x
    exact ⟨rfl,(hu y).mp ha⟩
  · have hn : x ≠ r := by
      intro he
      subst x
      exact outside_parent A o h r y ha hy.1
    exact False.elim (hx ⟨Relation.ReflTransGen.tail hy.1 ha,hn⟩)

theorem path_uses_child {V : Type} (A : V → V → Prop) (o : V) (h : Bicombining A o)
    (hc : ClosedCuts A) (r : V) (hr : Hybrid A r) (c : V)
    (hu : ∀ x, A r x ↔ x = c) (R : V → V → Prop) (he : ∀ x y, R x y → Undirected A x y)
    (y : V) (hpath : Relation.ReflTransGen R r y) (hy : Down A r y ∧ y ≠ r) : R r c := by
  induction hpath with
  | refl => exact False.elim (hy.2 rfl)
  | @tail u v _ huv ih =>
    by_cases hn : Down A r u ∧ u ≠ r
    · exact ih hn
    · obtain ⟨a,b⟩ := child_cut A o h hc r hr c hu u v (he _ _ huv) hn hy
      rwa [a,b] at huv

theorem blob_criterion {V : Type} (A : V → V → Prop) (o : V)
    (h : Bicombining A o) : BlobGalled A ↔ ClosedCuts A := by
  refine ⟨blob_cuts A o h,?_⟩
  intro hc r s hr _ hpath hb
  obtain ⟨c,hu⟩ := h.child r hr
  obtain ⟨hne,R,S,hR,hS,hp,hq,_,hd⟩ := hb
  have hs : Down A r s ∧ s ≠ r := ⟨hpath.to_reflTransGen,hne.symm⟩
  exact (hd _ _ (path_uses_child A o h hc r hr c hu R hR s hp hs)).1
    (path_uses_child A o h hc r hr c hu S hS s hq hs)

end

end GalledMinors
