module

public import LevelOneTriples.Defs

set_option autoImplicit false

@[expose] public section

namespace LevelOneTriples

open Finset Relation

variable {G : Network} {X : Finset Taxon} {u v w x y z : Vertex}


lemma same (G : Network) (x : Vertex) : Reach G x x := ReflTransGen.refl

lemma Arc.below (h : Arc G x y) : Reach G x y := ReflTransGen.single h

lemma Reach.chain (h : Reach G x y) (h' : Reach G y z) : Reach G x z :=
  ReflTransGen.trans h h'

lemma Reach.first (h : Reach G x y) (hne : x ≠ y) : ∃ z, Arc G x z ∧ Reach G z y :=
  (ReflTransGen.cases_head h).resolve_left hne

lemma Reach.last (h : Reach G x y) (hne : x ≠ y) : ∃ z, Reach G x z ∧ Arc G z y :=
  (ReflTransGen.cases_tail h).resolve_left (Ne.symm hne)

lemma Rooted.ends (h : Rooted G X) (ha : Arc G x y) :
    x ∈ G.vertices ∧ y ∈ G.vertices ∧ ¬ Reach G y x := h.2.2.1 _ _ ha

lemma Rooted.get (h : Rooted G X) (hx : x ∈ G.vertices) : Reach G G.root x :=
  h.2.2.2.1 _ hx

lemma Rooted.start (h : Rooted G X) (hx : Reach G x y) (hy : y ∈ G.vertices) : x ∈ G.vertices := by
  rcases eq_or_ne x y with rfl|hne
  · exact hy
  obtain ⟨z,hz,_⟩ := hx.first hne
  exact (h.ends hz).1

lemma Rooted.finish (h : Rooted G X) (hx : Reach G x y) (hy : x ∈ G.vertices) : y ∈ G.vertices := by
  rcases eq_or_ne x y with rfl|hne
  · exact hy
  obtain ⟨z,_,hz⟩ := hx.last hne
  exact (h.ends hz).2.1

lemma Rooted.anti (h : Rooted G X) (hx : Reach G x y) (hy : Reach G y x) : x = y := by
  by_contra he
  obtain ⟨z,hz,hzy⟩ := hx.first he
  exact (h.ends hz).2.2 (hzy.chain hy)

lemma Rooted.arc_ne (h : Rooted G X) (ha : Arc G x y) : x ≠ y := by
  rintro rfl
  exact (h.ends ha).2.2 (same _ _)

lemma Rooted.leaf (h : Rooted G X) {i : Taxon} (ha : i ∈ X) :
    Vertex.leaf i ∈ G.vertices := (h.2.2.2.2.1 _).mpr ha

lemma Rooted.no_leaf (h : Rooted G X) {i : Taxon} (ha : i ∈ X) (v : Vertex) :
    ¬ Arc G (.leaf i) v := by
  intro hh
  have hm : 0 < G.outdeg (.leaf i) :=
    card_pos.mpr ⟨(_,v), mem_filter.mpr ⟨hh,rfl⟩⟩
  exact hm.ne' (h.2.2.2.2.2.1 _ ha)

lemma Rooted.no_leaf_reach (h : Rooted G X) {i j : Taxon} (ha : i ∈ X) (hneq : i ≠ j) :
    ¬ Reach G (.leaf i) (.leaf j) := by
  intro h'
  obtain ⟨_,h₁,_⟩ := h'.first (by simpa using hneq)
  exact h.no_leaf ha _ h₁

lemma Rooted.unique_in (h : G.indeg x ≤ 1) (i : Arc G u x) (j : Arc G v x) : u = v :=
  congrArg Prod.fst (card_le_one.mp h (u,x) (mem_filter.mpr ⟨i,rfl⟩)
    (v,x) (mem_filter.mpr ⟨j,rfl⟩))

noncomputable def belowVertices (G : Network) (x : Vertex) : Finset Vertex := by
  classical
  exact G.vertices.filter fun v => Reach G x v

lemma Rooted.rank (h : Rooted G X) (hx : Reach G x y) (hne : x ≠ y) :
    (belowVertices G y).card < (belowVertices G x).card := by
  classical
  obtain ⟨_,ha,_⟩ := hx.first hne
  apply card_lt_card
  simp only [ssubset_def,belowVertices]
  constructor
  · intro z hz
    obtain ⟨hz₁,hz₂⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz₁,hx.chain hz₂⟩
  intro hc
  exact hne (h.anti hx (mem_filter.mp (hc (mem_filter.mpr ⟨(h.ends ha).1,same _ _⟩))).2)

lemma Rooted.extremal (h : Rooted G X) (P : Vertex → Prop)
    (hne : ∃ x ∈ G.vertices, P x) :
    ∃ z ∈ G.vertices, P z ∧ ∀ y ∈ G.vertices, P y → Reach G z y → y = z := by
  classical
  let A := G.vertices.filter P
  obtain ⟨x,hx,hxp⟩ := hne
  obtain ⟨z,hz,hmin⟩ := A.exists_min_image (fun v => (belowVertices G v).card)
    ⟨x, mem_filter.mpr ⟨hx,hxp⟩⟩
  refine ⟨z,(mem_filter.mp hz).1,(mem_filter.mp hz).2,?_⟩
  intro y hy hp hr
  by_contra hh
  exact (h.rank hr (Ne.symm hh)).not_ge (hmin y (mem_filter.mpr ⟨hy,hp⟩))

lemma Rooted.minimal (h : Rooted G X) (P : Vertex → Prop)
    (hne : ∃ x ∈ G.vertices, P x) :
    ∃ z ∈ G.vertices, P z ∧ ∀ y ∈ G.vertices, P y → Reach G y z → y = z := by
  classical
  let A := G.vertices.filter P
  obtain ⟨x,hx,hxp⟩ := hne
  obtain ⟨z,hz,hmax⟩ := A.exists_max_image (fun v => (belowVertices G v).card)
    ⟨x, mem_filter.mpr ⟨hx,hxp⟩⟩
  refine ⟨z,(mem_filter.mp hz).1,(mem_filter.mp hz).2,?_⟩
  intro y hy hp hr
  by_contra hh
  exact (h.rank hr hh).not_ge (hmax y (mem_filter.mpr ⟨hy,hp⟩))

lemma Rooted.diverge (h : Rooted G X) (hx : x ∈ G.vertices) (hy : y ∈ G.vertices)
    (hn : ¬ Reach G x y) (hm : ¬ Reach G y x) :
    ∃ t i j, Arc G t i ∧ Arc G t j ∧ i ≠ j ∧ Reach G i x ∧ Reach G j y ∧
      ¬ Reach G j x ∧ ¬ Reach G i y := by
  obtain ⟨t,_,⟨tx,ty⟩,hmin⟩ := h.extremal (fun v => Reach G v x ∧ Reach G v y)
    ⟨_,h.1,h.get hx,h.get hy⟩
  obtain ⟨i,ta,ax⟩ := tx.first (by rintro rfl; contradiction)
  obtain ⟨j,tb,by'⟩ := ty.first (by rintro rfl; contradiction)
  have n₁ (hbx : Reach G j x) : False :=
    h.arc_ne tb (hmin j (h.ends tb).2.1 ⟨hbx,by'⟩ tb.below).symm
  have n₂ (hay : Reach G i y) : False :=
    h.arc_ne ta (hmin i (h.ends ta).2.1 ⟨ax,hay⟩ ta.below).symm
  exact ⟨t,i,j,ta,tb,fun he => n₁ (he ▸ ax),ax,by',n₁,n₂⟩

end LevelOneTriples
