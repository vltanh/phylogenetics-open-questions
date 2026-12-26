module

public import LevelOneTriples.Fan

set_option autoImplicit false

@[expose] public section

namespace LevelOneTriples

open Finset Relation

variable {G : Network} {X : Finset Taxon} {u v w x y z : Vertex}

variable {C D : List Vertex} {e : Vertex × Vertex}

variable {t a b r : Vertex}


lemma LevelOne.exclusive (hl : LevelOne G) (h : Rooted G X)
    (ta : Arc G t a) (tb : Arc G t b) (tu : Arc G t u) (ne : a ≠ b)
    (ax : Reach G a x) (bx : Reach G b x) (ay : Reach G a y) (uy : Reach G u y) :
    u = a ∨ u = b := by
  by_cases hu : u = a
  · exact .inl hu
  obtain ⟨C,hC⟩ := h.fan ta tb ne ax bx
  obtain ⟨D,hD⟩ := h.fan ta tu (Ne.symm hu) ay uy
  have he := hl.coincide hC.valid hD.valid (h.arc_ne ta) hC.root (cycle_endpoints hC.left).2
    hD.root (cycle_endpoints hD.left).2
  obtain ⟨i,j,_,hn⟩ := hC.valid.neighbors hC.root
  have hi := (hn _).mp hC.left
  have hj := (hn _).mp hC.right
  have hk := (hn u).mp (he.symm ▸ hD.right)
  grind

lemma LevelOne.share (hl : LevelOne G) (h : Rooted G X)
    (ta : Arc G t a) (tb : Arc G t b) (ne : a ≠ b)
    (az : Reach G a z) (bz : Reach G b z)
    (au : Reach G a u) (nb : ¬ Reach G b u)
    (ux : Arc G u x) (xy : Reach G x y) (by' : Reach G b y) : Reach G x z := by
  obtain ⟨C,hC⟩ := h.fan ta tb ne az bz
  obtain ⟨D,hD,hx,_⟩ := h.fan_step ta tb ne au nb ux xy by'
  have he := hl.coincide hC.valid hD.valid (h.arc_ne ta) hC.root (cycle_endpoints hC.left).2
    hD.root (cycle_endpoints hD.left).2
  exact (hC.between _ (cycle_transport he.symm hx)).2

/-- `lem:cactus` -/
theorem cactus_lca (G : Network) (X : Finset Taxon) (h : Rooted G X) (hl : LevelOne G)
    (x y : Vertex) (hx : x ∈ G.vertices) (hy : y ∈ G.vertices) :
    ∃ v, Lca G x y v := by
  obtain ⟨p,hp,⟨px,py⟩,hmin⟩ := h.extremal (fun v => Reach G v x ∧ Reach G v y)
    ⟨_,h.1,h.get hx,h.get hy⟩
  refine ⟨p,hp,px,py,?_⟩
  intro q hq qx qy
  by_contra hq'
  have hp' (pq : Reach G p q) : False := hq' (hmin q hq ⟨qx,qy⟩ pq ▸ pq)
  obtain ⟨t,a,b,ta,tb,ne,ap,bq,nb,_⟩ := h.diverge hp hq hp' hq'
  obtain ⟨u,pu,ux⟩ := px.first (by rintro rfl; contradiction)
  have uy := hl.share h ta tb ne (ap.chain py) (bq.chain qy) ap nb pu ux (bq.chain qx)
  exact h.arc_ne pu (hmin _ (h.ends pu).2.1 ⟨ux,uy⟩ pu.below).symm

lemma LevelOne.exterior (hl : LevelOne G) (h : Rooted G X)
    (ta : Arc G t a) (tb : Arc G t b) (ne : a ≠ b)
    (az : Reach G a z) (bz : Reach G b z)
    (ax : Reach G a x) (vx : Reach G v x) (nv : ¬ Reach G t v) :
    Reach G v t := by
  by_contra hn
  have hv := h.start vx (h.finish ax (h.ends ta).2.1)
  obtain ⟨w,i,j,wi,wj,ne',it,jv,nt,_⟩ := h.diverge (h.ends ta).1 hv nv hn
  obtain ⟨C,hC⟩ := h.fan ta tb ne az bz
  obtain ⟨D,hD,ha,ht⟩ := h.fan_step wi wj ne' it nt ta ax (jv.chain vx)
  have he := hl.coincide hC.valid hD.valid (h.arc_ne ta) hC.root (cycle_endpoints hC.left).2 ht ha
  have tw := (hC.between w (cycle_transport he.symm hD.root)).1
  exact (h.ends wi).2.2 (it.chain tw)

lemma Lca.swap (hx : Lca G x y u) : Lca G y x u :=
  ⟨hx.1,hx.2.2.1,hx.2.1,fun t ht ty tx => hx.2.2.2 t ht tx ty⟩

lemma Lca.unique (hx : Lca G x y u) (hy : Lca G x y v) (h : Rooted G X) : u = v :=
  h.anti (hy.2.2.2 _ hx.1 hx.2.1 hx.2.2.1) (hx.2.2.2 _ hy.1 hy.2.1 hy.2.2.1)

lemma Lca.blocked (hx : Lca G x y t) (h : Rooted G X)
    (ta : Arc G t a) (ax : Reach G a x) : ¬ Reach G a y :=
  fun ay => (h.ends ta).2.2 (hx.2.2.2 _ (h.ends ta).2.1 ax ay)

lemma Lca.low (hxy : Lca G x y u) (h : Rooted G X)
    (ta : Arc G t a) (ax : Reach G a x) (ay : Reach G a y) : Descendant G u t := by
  have ha := hxy.2.2.2 _ (h.ends ta).2.1 ax ay
  exact ⟨by rintro rfl; exact (h.ends ta).2.2 ha, ta.below.chain ha⟩

lemma Lca.cross (hxy : Lca G x y u)
    (tx : Reach G t x) (ty : Reach G t y) (ht : t ∈ G.vertices)
    (sep : ∀ i, Arc G t i → Reach G i x → ¬ Reach G i y) : Lca G x y t := by
  have tu := hxy.2.2.2 _ ht tx ty
  rcases eq_or_ne t u with rfl|hne
  · exact hxy
  obtain ⟨i,ti,iu⟩ := tu.first hne
  exact False.elim (sep i ti (iu.chain hxy.2.1) (iu.chain hxy.2.2.1))

end LevelOneTriples
