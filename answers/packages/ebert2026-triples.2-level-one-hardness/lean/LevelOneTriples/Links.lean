module

public import LevelOneTriples.Order

set_option autoImplicit false

@[expose] public section

namespace LevelOneTriples

open Finset Relation

variable {G : Network} {X : Finset Taxon} {u v w x y z : Vertex}

variable {C D : List Vertex} {e : Vertex × Vertex}


def links (x : Vertex) (C : List Vertex) (y : Vertex) := (x::C).zip (C++[y])

@[simp] lemma links_nil : links x [] y = [(x,y)] := rfl
@[simp] lemma links_cons : links x (y::C) z = (x,y) :: links y C z := rfl

lemma links_split (x : Vertex) (C : List Vertex) (u : Vertex) (D : List Vertex) (y : Vertex) :
    links x (C ++ u::D) y = links x C u ++ links u D y := by
  induction C generalizing x with
  | nil => rfl
  | cons i C ih => simp [ih]

lemma links_rev : e ∈ links x C.reverse y ↔ e.swap ∈ links y C x := by
  induction C generalizing y with
  | nil => simp [Prod.ext_iff, and_comm]
  | cons t C ih =>
    rw [List.reverse_cons, links_split]
    simp only [List.mem_append, links_nil, ih, links_cons, List.mem_cons]
    simp [Prod.ext_iff, and_comm, or_comm]

lemma links_ends (he : e ∈ links x C y) : e.1 ∈ x::C ∧ e.2 ∈ C++[y] := by
  constructor
  · rw [← List.map_fst_zip (l₁ := x::C) (l₂ := C++[y]) (by simp)]
    exact List.mem_map_of_mem he
  · rw [← List.map_snd_zip (l₁ := x::C) (l₂ := C++[y]) (by simp)]
    exact List.mem_map_of_mem he

lemma links_head (hx : x ∉ C) (he : (x,z) ∈ links x C y) :
    (C++[y]).head? = some z := by
  cases C with
  | nil => simpa [eq_comm] using he
  | cons a C =>
    rcases List.mem_cons.mp he with h|h
    · cases h; rfl
    exact False.elim (hx (links_ends h).1)

lemma cycle_mem : (x,y) ∈ cycleEdges C ↔
    (x,y) ∈ cyclicPairs C ∨ (y,x) ∈ cyclicPairs C := by
  simp only [cycleEdges, List.mem_toFinset, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false]
  constructor
  · rintro ⟨⟨a,b⟩,h,h₁|h₂⟩
    · exact Or.inl (h₁.symm ▸ h)
    · cases h₂
      exact Or.inr h
  · rintro (h|h)
    · exact ⟨_,h,Or.inl rfl⟩
    · exact ⟨_,h,Or.inr rfl⟩

lemma cycle_symm (h : (x,y) ∈ cycleEdges C) : (y,x) ∈ cycleEdges C :=
  cycle_mem.mpr (cycle_mem.mp h).symm

lemma IsCycle.directed (h : IsCycle G C) (he : (x,y) ∈ cycleEdges C) : Arc G x y ∨ Arc G y x := by
  rcases cycle_mem.mp he with hm|hm
  · exact h.2.2 _ hm
  · exact (h.2.2 _ hm).symm

lemma cycle_endpoints (he : (x,y) ∈ cycleEdges C) : x ∈ C ∧ y ∈ C := by
  cases C with
  | nil => simp [cycle_mem, cyclicPairs] at he
  | cons a C =>
    have endp (i j : Vertex) (h : (i,j) ∈ cyclicPairs (a::C)) : i ∈ a::C ∧ j ∈ a::C := by
      have hh : (i,j) ∈ links a C a := h
      exact ⟨(links_ends hh).1, by simpa [or_comm] using (links_ends hh).2⟩
    rcases cycle_mem.mp he with h|h
    · exact endp _ _ h
    · exact (endp _ _ h).symm

lemma cycle_incident (hx : x ∈ C) : ∃ y, (x,y) ∈ cycleEdges C := by
  have hm : x ∈ (cyclicPairs C).map Prod.fst := by
    rw [cyclicPairs,List.map_fst_zip]
    · exact hx
    · cases C <;> simp
  obtain ⟨⟨a,b⟩,he,rfl⟩ := List.mem_map.mp hm
  exact ⟨b,cycle_mem.mpr (Or.inl he)⟩

lemma cycle_transport (he : cycleEdges C = cycleEdges D) (hx : x ∈ C) : x ∈ D := by
  obtain ⟨_,h⟩ := cycle_incident hx
  exact (cycle_endpoints (he ▸ h)).1

lemma LevelOne.coincide (h : LevelOne G) (hc : IsCycle G C) (hd : IsCycle G D)
    (hne : x ≠ y) (hx : x ∈ C) (hy : y ∈ C) (hx' : x ∈ D) (hy' : y ∈ D) :
    cycleEdges C = cycleEdges D := by
  by_contra hdif
  exact hne (card_le_one.mp (h C D hc hd hdif) _
    (by simp [hx,hx']) _ (by simp [hy,hy']))


lemma cycle_pairs_head : cyclicPairs (x::C) = links x C x := rfl

lemma cycle_rotate (h : IsCycle G C) (hx : x ∈ C) :
    ∃ L, IsCycle G (x::L) ∧ cycleEdges C = cycleEdges (x::L) := by
  obtain ⟨A,B,rfl⟩ := List.mem_iff_append.mp hx
  refine ⟨B++A,?_,?_⟩
  · refine ⟨by simpa [add_comm, add_left_comm, add_assoc] using h.1,?_,?_⟩
    · exact List.nodup_append_comm.mp h.2.1
    · intro e he
      apply h.2.2
      cases A with
      | nil => simpa using he
      | cons y A =>
        rw [List.cons_append,cycle_pairs_head,links_split,List.mem_append]
        rw [cycle_pairs_head,links_split,List.mem_append] at he
        exact he.symm
  · ext ⟨i,j⟩
    cases A with
    | nil => simp
    | cons y A =>
      simp only [List.cons_append, cycle_mem, cycle_pairs_head, links_split, List.mem_append]
      tauto

lemma head_neighbor_set (h : (x::y::C++[z]).Nodup) (v : Vertex) :
    (x,v) ∈ cycleEdges (x::y::C++[z]) ↔ v = y ∨ v = z := by
  have hx : x ∉ y::C++[z] := (List.nodup_cons.mp h).1
  rw [cycle_mem]
  change ((x,v) ∈ links x (y::C++[z]) x ∨ (v,x) ∈ links x (y::C++[z]) x) ↔ _
  constructor
  · rintro (h₁|h₂)
    · exact Or.inl (by simpa [eq_comm] using links_head hx h₁)
    have h₃ : (x,v) ∈ links x (y::C++[z]).reverse x := links_rev.mpr h₂
    exact Or.inr (by simpa [eq_comm] using links_head (List.mem_reverse.not.mpr hx) h₃)
  · rintro (rfl|rfl)
    · exact Or.inl (List.mem_cons_self ..)
    · right
      rw [links_split]
      exact List.mem_append_right _ (List.mem_cons_self ..)

lemma IsCycle.neighbors (h : IsCycle G C) (hx : x ∈ C) :
    ∃ y z, y ≠ z ∧ ∀ v, (x,v) ∈ cycleEdges C ↔ v = y ∨ v = z := by
  obtain ⟨L,hL,he⟩ := cycle_rotate h hx
  have hlen := hL.1
  have hnodup := hL.2.1
  cases L with
  | nil => simp at hlen
  | cons y L =>
    induction L using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton m z =>
      rw [he]
      exact ⟨y,z,by
        have hzy := (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1
        exact fun h => hzy (by simp [h]),head_neighbor_set hnodup⟩

end LevelOneTriples
