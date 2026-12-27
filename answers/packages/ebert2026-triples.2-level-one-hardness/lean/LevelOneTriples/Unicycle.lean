module

public import LevelOneTriples.Links

set_option autoImplicit false

@[expose] public section

namespace LevelOneTriples

open Finset Relation

variable {G : Network} {X : Finset Taxon} {u v w x y z : Vertex}

variable {C D : List Vertex} {e : Vertex × Vertex}


lemma IsCycle.vertex (hc : IsCycle G C) (h : Rooted G X) (hx : x ∈ C) : x ∈ G.vertices := by
  obtain ⟨_,he⟩ := cycle_incident hx
  rcases hc.directed he with h₁|h₁
  · exact (h.ends h₁).1
  exact (h.ends h₁).2.1

lemma IsCycle.sink (hc : IsCycle G C) (h : Rooted G X) :
    ∃ v, Reticulation G v ∧ ∃ i j, i ≠ j ∧ Arc G i v ∧ Arc G j v ∧
      (i,v) ∈ cycleEdges C ∧ (j,v) ∈ cycleEdges C := by
  have hlen := hc.1
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil C (show C ≠ [] from List.ne_nil_of_length_pos (by omega))
  obtain ⟨v,hv,hc',hm⟩ := h.extremal (fun v => v ∈ C) ⟨x,hc.vertex h hx,hx⟩
  have incoming (y : Vertex) (he : (v,y) ∈ cycleEdges C) : Arc G y v := by
    rcases hc.directed he with hu|hu
    · exact False.elim (h.arc_ne hu (hm y (h.ends hu).2.1 (cycle_endpoints he).2 hu.below).symm)
    exact hu
  obtain ⟨i,j,ne,hij⟩ := hc.neighbors hc'
  have hi := (hij i).mpr (Or.inl rfl)
  have hj := (hij j).mpr (Or.inr rfl)
  exact ⟨v,⟨hv,lt_of_not_ge (fun h' => ne (Rooted.unique_in h' (incoming _ hi) (incoming _ hj)))⟩,
    _,_,ne,incoming _ hi,incoming _ hj,cycle_symm hi,cycle_symm hj⟩

lemma IsCycle.all_parents (hc : IsCycle G C) (h : Rooted G X)
    (hr : OneReticulation G) (hv : Reticulation G v) (h₂ : G.indeg v = 2)
    (hu : Arc G u v) : (u,v) ∈ cycleEdges C := by
  obtain ⟨r,hh,i,j,ne,hi,hj,hei,hej⟩ := hc.sink h
  have hv' := hr.unique hh hv
  subst r
  obtain ⟨p,q,_,he⟩ := card_eq_two.mp h₂
  have either (k : Vertex) (hk : Arc G k v) : (k,v) = p ∨ (k,v) = q := by
    rw [← mem_singleton (a := q), ← mem_insert, ← he]
    exact mem_filter.mpr ⟨hk,rfl⟩
  have hi' := either _ hi
  have hj' := either _ hj
  have hu' := either _ hu
  grind

lemma IsCycle.other (hc : IsCycle G C) (he : (v,u) ∈ cycleEdges C) :
    ∃ w, w ≠ u ∧ (v,w) ∈ cycleEdges C ∧ ∀ i, (v,i) ∈ cycleEdges C → i = u ∨ i = w := by
  obtain ⟨i,j,ne,hs⟩ := hc.neighbors (cycle_endpoints he).1
  rcases (hs _).mp he with rfl|rfl
  · exact ⟨j,ne.symm,(hs _).mpr (Or.inr rfl),fun _ => (hs _).mp⟩
  exact ⟨i,ne,(hs _).mpr (Or.inl rfl),fun _ h => ((hs _).mp h).symm⟩

lemma cycle_parent (hc : IsCycle G C) (hd : IsCycle G D)
    (h : SemiBinary G X) (hr : OneReticulation G) (hu : Arc G u v)
    (outgoing : ∀ w, Arc G v w → ((v,w) ∈ cycleEdges C ↔ (v,w) ∈ cycleEdges D))
    (he : (u,v) ∈ cycleEdges C) : (u,v) ∈ cycleEdges D := by
  by_cases hh : 1 < G.indeg v
  · have hr' : Reticulation G v := ⟨(h.1.ends hu).2.1,hh⟩
    exact hd.all_parents h.1 hr hr' (h.2 _ hr').1 hu
  have ho {L} (hL : IsCycle G L) {i} (hi : (v,i) ∈ cycleEdges L) (ne : i ≠ u) :
      Arc G v i :=
    (hL.directed hi).resolve_right (fun hp => ne (Rooted.unique_in (le_of_not_gt hh) hp hu))
  obtain ⟨w,ne,hw,hc'⟩ := hc.other (cycle_symm he)
  obtain ⟨z,ne',hz,_⟩ := hd.other ((outgoing _ (ho hc hw ne)).mp hw)
  by_cases hzu : z = u
  · subst z; exact cycle_symm hz
  exact False.elim (ne' ((hc' _ ((outgoing _ (ho hd hz hzu)).mpr hz)).resolve_left hzu))

lemma cycle_same (hc : IsCycle G C) (hd : IsCycle G D)
    (h : SemiBinary G X) (hr : OneReticulation G) : cycleEdges C = cycleEdges D := by
  have hdirect (i j : Vertex) (hi : Arc G i j) :
      (i,j) ∈ cycleEdges C ↔ (i,j) ∈ cycleEdges D := by
    by_contra hn
    let P := fun y => ∃ x, Arc G x y ∧ ¬ ((x,y) ∈ cycleEdges C ↔ (x,y) ∈ cycleEdges D)
    obtain ⟨v,_,⟨u,hu,hne⟩,hmin⟩ := h.1.extremal P ⟨j,(h.1.ends hi).2.1,i,hi,hn⟩
    have hx (w : Vertex) (hw : Arc G v w) :
        (v,w) ∈ cycleEdges C ↔ (v,w) ∈ cycleEdges D := by
      by_contra hn'
      exact h.1.arc_ne hw (hmin w (h.1.ends hw).2.1 ⟨_,hw,hn'⟩ hw.below).symm
    exact hne ⟨cycle_parent hc hd h hr hu hx,
      cycle_parent hd hc h hr hu (fun _ hw => (hx _ hw).symm)⟩
  ext ⟨i,j⟩
  constructor
  · intro he
    rcases hc.directed he with hi|hi
    · exact (hdirect _ _ hi).mp he
    exact cycle_symm ((hdirect _ _ hi).mp (cycle_symm he))
  · intro he
    rcases hd.directed he with hi|hi
    · exact (hdirect _ _ hi).mpr he
    exact cycle_symm ((hdirect _ _ hi).mpr (cycle_symm he))

/-- `lem:cactus` -/
theorem one_reticulation_level_one (G : Network) (X : Finset Taxon)
    (h : SemiBinary G X) (hr : OneReticulation G) : LevelOne G := by
  exact fun _ _ hc hd he => False.elim (he (cycle_same hc hd h hr))

end LevelOneTriples
