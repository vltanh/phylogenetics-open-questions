module

public import LevelOneTriples.Links

set_option autoImplicit false

@[expose] public section

namespace LevelOneTriples

open Finset Relation

variable {G : Network} {X : Finset Taxon} {u v w x y z : Vertex}

variable {C D : List Vertex} {e : Vertex × Vertex}

variable {t a b r : Vertex}


structure Route (G : Network) (x : Vertex) (L : List Vertex) (y : Vertex) : Prop where
  head : (L++[y]).head? = some x
  arcs : ∀ t, Arc G t x → ∀ e ∈ links t L y, Arc G e.1 e.2
  simple : L.Nodup
  between : ∀ v ∈ L, Reach G x v ∧ Reach G v y ∧ v ≠ y
  path : Reach G x y

lemma Rooted.route (h : Rooted G X) (hr : Reach G x y) : ∃ L, Route G x L y := by
  induction hr using ReflTransGen.head_induction_on with
  | refl => exact ⟨[],rfl,fun _ ht e he => by simpa using
      (show Arc G e.1 e.2 from by obtain rfl := List.mem_singleton.mp he; exact ht),
      by simp, by simp, same _ _⟩
  | @head i j h₁ h₂ ih =>
    obtain ⟨L,hL⟩ := ih
    have hne : ¬ Reach G j i := (h.ends h₁).2.2
    refine ⟨i::L,rfl,?_,List.nodup_cons.mpr ⟨fun he => hne (hL.between i he).1,hL.simple⟩,
      ?_,h₁.below.chain h₂⟩
    · intro t ht e he
      rcases List.mem_cons.mp he with rfl|he
      · exact ht
      · exact hL.arcs i h₁ e he
    · intro v hv
      rcases List.mem_cons.mp hv with rfl|hv
      · exact ⟨same _ _,h₁.below.chain h₂,fun he => hne (he ▸ h₂)⟩
      obtain ⟨hv₁,hv₂,hv₃⟩ := hL.between v hv
      exact ⟨h₁.below.chain hv₁,hv₂,hv₃⟩

lemma Route.join (h : Rooted G X) (h₁ : Route G x C y) (h₂ : Arc G y z)
    (h₃ : Route G z D r) : Route G x (C++y::D) r := by
  have hy := (h.ends h₂).2.2
  have hp := h₂.below.chain h₃.path
  refine ⟨?_,?_,?_,?_,h₁.path.chain hp⟩
  · cases C <;> exact h₁.head
  · intro t ht e he
    rw [links_split] at he
    exact (List.mem_append.mp he).elim (h₁.arcs _ ht e) (h₃.arcs _ h₂ e)
  · refine List.nodup_append.mpr ⟨h₁.simple,
      List.nodup_cons.mpr ⟨fun he => hy (h₃.between _ he).1,h₃.simple⟩,?_⟩
    intro i hi j hj he
    subst j
    rcases List.mem_cons.mp hj with rfl|hj
    · exact (h₁.between _ hi).2.2 rfl
    exact hy ((h₃.between _ hj).1.chain (h₁.between _ hi).2.1)
  · intro i hi
    rcases List.mem_append.mp hi with hi|hi
    · obtain ⟨hi₁,hi₂,_⟩ := h₁.between i hi
      refine ⟨hi₁,hi₂.chain hp,?_⟩
      rintro rfl
      exact hy (h₃.path.chain hi₂)
    rcases List.mem_cons.mp hi with rfl|hi
    · refine ⟨h₁.path,hp,?_⟩
      rintro rfl
      exact hy h₃.path
    obtain ⟨hi₁,hi₂,hi₃⟩ := h₃.between i hi
    exact ⟨h₁.path.chain (h₂.below.chain hi₁),hi₂,hi₃⟩

lemma Route.start (h₁ : Route G x C y) : x ∈ C++[y] := by
  have hh := h₁.head
  cases C with
  | nil => simp [← (show y = x by simpa using hh)]
  | cons u C => simp [← (show u = x by simpa using hh)]

lemma Route.first_edge (h₁ : Route G x C y) (t : Vertex) :
    (t,x) ∈ links t C y := by
  have hh := h₁.head
  cases C with
  | nil => simp [← (show y = x by simpa using hh)]
  | cons u C => simp [← (show u = x by simpa using hh)]

structure Fan (G : Network) (t a b z : Vertex) (C : List Vertex) : Prop where
  valid : IsCycle G C
  root : t ∈ C
  left : (t,a) ∈ cycleEdges C
  right : (t,b) ∈ cycleEdges C
  between : ∀ v ∈ C, Reach G t v ∧ Reach G v z


lemma Rooted.fan_paths (h : Rooted G X) (ta : Arc G t a) (tb : Arc G t b)
    (ne : a ≠ b) (hl : Route G a C r) (hr : Route G b D r)
    (sep : ∀ i ∈ C, ¬ Reach G b i) (rz : Reach G r z) :
    Fan G t a b z (t::(C++r::D.reverse)) := by
  have lt₁ : t ∉ C := fun hc => (h.ends ta).2.2 (hl.between _ hc).1
  have lt₂ : t ∉ D := fun hd => (h.ends tb).2.2 (hr.between _ hd).1
  have lt₃ : t ≠ r := by rintro rfl; exact (h.ends ta).2.2 hl.path
  have pairs : cyclicPairs (t::(C++r::D.reverse)) = links t C r ++ links r D.reverse t := by
    rw [cycle_pairs_head,links_split]
  refine ⟨⟨?_,?_,?_⟩,List.mem_cons_self ..,?_,?_,?_⟩
  · have hlen : C.length + D.length ≠ 0 := by
      intro he
      have ha := hl.head
      have hb := hr.head
      simp only [Nat.add_eq_zero_iff,List.length_eq_zero_iff] at he
      simp [he.1] at ha
      simp [he.2] at hb
      exact ne (ha.symm.trans hb)
    simp only [List.length_cons, List.length_append, List.length_reverse]
    omega
  · refine List.nodup_cons.mpr ⟨by simp [lt₁,lt₂,lt₃],?_⟩
    refine List.nodup_append.mpr ⟨hl.simple,List.nodup_cons.mpr ⟨?_,by simpa using hr.simple⟩,?_⟩
    · simp only [List.mem_reverse]
      exact fun he => (hr.between _ he).2.2 rfl
    · intro i hi j hj he
      subst j
      rcases List.mem_cons.mp hj with rfl|hj
      · exact (hl.between _ hi).2.2 rfl
      exact sep i hi (hr.between _ (List.mem_reverse.mp hj)).1
  · intro e he
    rw [pairs] at he
    rcases List.mem_append.mp he with he|he
    · exact Or.inl (hl.arcs _ ta e he)
    exact Or.inr (hr.arcs _ tb _ (links_rev.mp he))
  · rw [cycle_mem,pairs]
    exact Or.inl (List.mem_append_left _ (hl.first_edge _))
  · rw [cycle_mem,pairs]
    exact Or.inr (List.mem_append_right _ (links_rev.mpr (hr.first_edge _)))
  · intro v hv
    simp only [List.mem_cons, List.mem_append, List.mem_reverse] at hv
    rcases hv with rfl|hv|rfl|hv
    · exact ⟨same _ _,ta.below.chain (hl.path.chain rz)⟩
    · obtain ⟨h₁,h₂,_⟩ := hl.between v hv
      exact ⟨ta.below.chain h₁,h₂.chain rz⟩
    · exact ⟨ta.below.chain hl.path,rz⟩
    obtain ⟨h₁,h₂,_⟩ := hr.between v hv
    exact ⟨tb.below.chain h₁,h₂.chain rz⟩

lemma Rooted.fan_through (h : Rooted G X) (ta : Arc G t a) (tb : Arc G t b)
    (ne : a ≠ b) (xz : Reach G x z) (bz : Reach G b z)
    (path : ∀ r, Reach G x r →
      ∃ L, Route G a L r ∧ x ∈ L++[r] ∧ u ∈ L++[r] ∧ ∀ i ∈ L, Reach G b i → Reach G x i) :
    ∃ C, Fan G t a b z C ∧ x ∈ C ∧ u ∈ C := by
  obtain ⟨r,_,⟨xr,br,rz⟩,hmin⟩ := h.minimal
    (fun v => Reach G x v ∧ Reach G b v ∧ Reach G v z)
    ⟨_,h.finish bz (h.ends tb).2.1,xz,bz,same _ _⟩
  obtain ⟨C,hl,hx,hu,hp⟩ := path _ xr
  obtain ⟨D,hr⟩ := h.route br
  have hw (i : Vertex) (hi : i ∈ C) (hb : Reach G b i) : False := by
    obtain ⟨_,ir,ne'⟩ := hl.between _ hi
    exact ne' (hmin i (h.finish hb (h.ends tb).2.1) ⟨hp _ hi hb,hb,ir.chain rz⟩ ir)
  refine ⟨_,h.fan_paths ta tb ne hl hr hw rz,?_⟩
  simp only [List.mem_append,List.mem_singleton] at hx hu
  simp only [List.mem_cons,List.mem_append]
  tauto

lemma Rooted.fan (h : Rooted G X) (ta : Arc G t a) (tb : Arc G t b)
    (ne : a ≠ b) (az : Reach G a z) (bz : Reach G b z) :
    ∃ C, Fan G t a b z C := by
  obtain ⟨C,hc,_⟩ := h.fan_through (u := a) ta tb ne az bz (by
    intro r ar
    obtain ⟨L,hL⟩ := h.route ar
    exact ⟨L,hL,hL.start,hL.start,fun i hi _ => (hL.between i hi).1⟩)
  exact ⟨C,hc⟩

lemma Rooted.fan_step (h : Rooted G X) (ta : Arc G t a) (tb : Arc G t b)
    (ne : a ≠ b) (ap : Reach G a u) (n : ¬ Reach G b u) (ux : Arc G u x)
    (xz : Reach G x z) (bz : Reach G b z) :
    ∃ C, Fan G t a b z C ∧ x ∈ C ∧ u ∈ C := by
  apply h.fan_through ta tb ne xz bz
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

end LevelOneTriples
