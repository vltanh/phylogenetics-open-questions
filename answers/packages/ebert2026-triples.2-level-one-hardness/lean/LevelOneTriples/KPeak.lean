module

public import LevelOneTriples.Main
public import LevelOneTriples.KLevelDefs

set_option autoImplicit false

@[expose] public section

namespace LevelOneTriples

open Finset Relation

variable {G : Network} {X : Finset Taxon} {u v w x y z : Vertex}

variable {C D : List Vertex} {e : Vertex × Vertex}

variable {t a b r : Vertex}

variable {k : ℕ} {R : Finset Vertex}

lemma Peak.retic (hp : Peak G C r) (h : Rooted G X) (hc : IsCycle G C) :
    Reticulation G r := by
  have incoming (v : Vertex) (he : (r,v) ∈ cycleEdges C) : Arc G v r :=
    (hc.directed he).resolve_left (fun hu => (h.ends hu).2.2 (hp.2 _ (cycle_endpoints he).2))
  obtain ⟨i,j,ne,hij⟩ := hc.neighbors hp.1
  have hi := incoming i ((hij i).mpr (.inl rfl))
  have hj := incoming j ((hij j).mpr (.inr rfl))
  exact ⟨(h.ends hi).2.1,lt_of_not_ge (fun h' => ne (Rooted.unique_in h' hi hj))⟩

/-- `lem:packed` -/
theorem global_level (G : Network) (X : Finset Taxon) (k : ℕ)
    (h : Rooted G X) (hk : KGlobal G k) : LevelAtMost G k := by
  exact fun _ _ => ⟨G.vertices,fun _ _ hc _ hp => (hp.retic h hc).1,hk⟩

lemma Rooted.peak_through (h : Rooted G X) (ta : Arc G t a) (tb : Arc G t b)
    (ne : a ≠ b) (xz : Reach G x z) (bz : Reach G b z)
    (path : ∀ r, Reach G x r →
      ∃ L, Route G a L r ∧ x ∈ L++[r] ∧ u ∈ L++[r] ∧ ∀ i ∈ L, Reach G b i → Reach G x i) :
    ∃ C r, Fan G t a b z C ∧ x ∈ C ∧ u ∈ C ∧ Peak G C r ∧ Reach G b r := by
  obtain ⟨r,_,⟨xr,br,rz⟩,hmin⟩ := h.minimal
    (fun v => Reach G x v ∧ Reach G b v ∧ Reach G v z)
    ⟨_,h.finish bz (h.ends tb).2.1,xz,bz,same _ _⟩
  obtain ⟨C,hl,hx,hu,hp⟩ := path _ xr
  obtain ⟨D,hr⟩ := h.route br
  have hw (i : Vertex) (hi : i ∈ C) (hb : Reach G b i) : False := by
    obtain ⟨_,ir,ne'⟩ := hl.between _ hi
    exact ne' (hmin i (h.finish hb (h.ends tb).2.1) ⟨hp _ hi hb,hb,ir.chain rz⟩ ir)
  have hf := h.fan_paths ta tb ne hl hr hw (same _ _)
  refine ⟨_,r,h.fan_paths ta tb ne hl hr hw rz,?_,?_,⟨by simp,fun _ hi => (hf.between _ hi).2⟩,br⟩
  all_goals
    simp only [List.mem_append,List.mem_singleton] at hx hu
    simp only [List.mem_cons,List.mem_append]
    tauto

lemma Rooted.peak (h : Rooted G X) (ta : Arc G t a) (tb : Arc G t b)
    (ne : a ≠ b) (az : Reach G a z) (bz : Reach G b z) :
    ∃ C r, Fan G t a b z C ∧ Peak G C r ∧ Reach G b r := by
  obtain ⟨C,r,hc,_,_,hp,hb⟩ := h.peak_through (u := a) ta tb ne az bz (by
    intro r ar
    obtain ⟨L,hL⟩ := h.route ar
    exact ⟨L,hL,hL.start,hL.start,fun i hi _ => (hL.between i hi).1⟩)
  exact ⟨C,r,hc,hp,hb⟩

lemma Rooted.peak_step (h : Rooted G X) (ta : Arc G t a) (tb : Arc G t b)
    (ne : a ≠ b) (ap : Reach G a u) (n : ¬ Reach G b u) (ux : Arc G u x)
    (xz : Reach G x z) (bz : Reach G b z) :
    ∃ C r, Fan G t a b z C ∧ x ∈ C ∧ u ∈ C ∧ Peak G C r ∧ Reach G b r := by
  apply h.peak_through ta tb ne xz bz
  intro r xr
  obtain ⟨C,hC⟩ := h.route ap
  obtain ⟨D,hD⟩ := h.route xr
  refine ⟨_,Route.join h hC ux hD,?_,?_,?_⟩
  · rw [List.append_assoc]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ hD.start)
  · simp
  intro i hi hb
  rcases List.mem_append.mp hi with hi|hi
  · exact False.elim (n (hb.chain (hC.between _ hi).2.1))
  rcases List.mem_cons.mp hi with rfl|hi
  · contradiction
  exact (hD.between _ hi).1

lemma Cover.hop (hc : Cover G C R) (hd : IsCycle G D)
    (ne : x ≠ y) (cx : x ∈ C) (cy : y ∈ C) (dx : x ∈ D) (dy : y ∈ D) :
    Cover G D R :=
  fun _ hp => hc _ (ReflTransGen.head ⟨hd,x,y,ne,cx,cy,dx,dy⟩ hp)

def Covered (G : Network) (R : Finset Vertex) (t a : Vertex) : Prop :=
  ∀ C, IsCycle G C → t ∈ C → a ∈ C → Cover G C R

lemma Cover.pin (hc : Cover G C R) (h : Rooted G X) (ta : Arc G t a)
    (ht : t ∈ C) (ha : a ∈ C) : Covered G R t a :=
  fun _ hd dt da => hc.hop hd (h.arc_ne ta) ht ha dt da

lemma Covered.move (hc : Covered G R t a) (h : Rooted G X) (ta : Arc G t a)
    (tb : Arc G t b) (ne : a ≠ b) (az : Reach G a z) (bz : Reach G b z) :
    Covered G R t b := by
  obtain ⟨C,hf⟩ := h.fan ta tb ne az bz
  exact (hc _ hf.valid hf.root (cycle_endpoints hf.left).2).pin h tb hf.root
    (cycle_endpoints hf.right).2

lemma Covered.merge (hc : Covered G R t a) (h : Rooted G X) (ta : Arc G t a)
    (tb : Arc G t b) (ne : a ≠ b) (az : Reach G a z) (bz : Reach G b z) :
    ∃ r ∈ R, Reticulation G r ∧ Reach G a r ∧ Reach G b r ∧ Reach G r z := by
  obtain ⟨C,r,hf,hp,hr⟩ := h.peak ta tb ne az bz
  have ha := (cycle_endpoints hf.left).2
  exact ⟨r,hc C hf.valid hf.root ha _ .refl hf.valid r hp,hp.retic h hf.valid,
    hp.2 a ha,hr,(hf.between _ hp.1).2⟩

lemma Covered.via (hc : Covered G R t a) (h : Rooted G X) (ta : Arc G t a)
    (tb : Arc G t b) (ne : a ≠ b) (au : Reach G a u) (nb : ¬ Reach G b u)
    (uz : Reach G u z) (bz : Reach G b z) :
    ∃ r ∈ R, Reticulation G r ∧ Descendant G r u ∧ Reach G b r ∧ Reach G r z := by
  obtain ⟨x,ux,xz⟩ := uz.first (by rintro rfl; contradiction)
  obtain ⟨C,r,hf,hx,_,hp,hr⟩ := h.peak_step ta tb ne au nb ux xz bz
  have ha := (cycle_endpoints hf.left).2
  have xr := hp.2 _ hx
  exact ⟨r,hc C hf.valid hf.root ha _ .refl hf.valid r hp,hp.retic h hf.valid,
    ⟨by rintro rfl; exact (h.ends ux).2.2 xr,ux.below.chain xr⟩,hr,(hf.between _ hp.1).2⟩

end LevelOneTriples
