module

public import CoopMinimumFaces.Suppress
public import Mathlib.Data.Finset.Prod

set_option autoImplicit false

@[expose] public section

namespace CoopMinimumFaces

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

open Equiv Equiv.Perm CombinatorialMap

variable {D : Type}  {M N : CombinatorialMap D} {x y z a : D} {p q : List D}
  {w : D → ℚ} {n : ℕ} {t : Fin n → D} {d : MetricTable}

def sites (M : CombinatorialMap D) (y : D) : List D → Finset (Set D)
  | [] => {vertex M y}
  | a :: p => insert (vertex M a) (sites M y p)

def links (M : CombinatorialMap D) (p : List D) : Finset (Set D) :=
  (p.map (edge M)).toFinset

@[simp] theorem links_nil : links M [] = ∅ := rfl

@[simp] theorem links_cons : links M (a::p) = insert (edge M a) (links M p) := by
  simp [links]

@[simp] theorem links_append : links M (p ++ q) = links M p ∪ links M q := by
  simp [links]

@[simp] theorem links_back : links M (p.reverse.map M.rev) = links M p := by
  have h : edge M ∘ M.rev = edge M := funext (edge_rev M)
  simp [links, List.map_reverse, h]

theorem link_of_mem (ha : a ∈ p) : edge M a ∈ links M p :=
  List.mem_toFinset.mpr (List.mem_map_of_mem ha)

theorem walk.links_active [Finite D] (hp : walk M x p y) : links M p ⊆ tab M.edges := by
  intro e he
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
  exact mem_tab.mpr (pair_mem (hp.active ha))

theorem walk.sites_active [Finite D] (hp : walk M x p y) (hy : y ∈ M.darts) :
    sites M y p ⊆ tab M.vertices := by
  induction p generalizing x with
  | nil => exact singleton_subset_iff.mpr (mem_tab.mpr (class_mem hy))
  | cons a p ih =>
    rw [sites]
    exact insert_subset (mem_tab.mpr (class_mem hp.1)) (ih hp.2.2)

theorem site_end (M : CombinatorialMap D) (y : D) (p : List D) : vertex M y ∈ sites M y p := by
  induction p with
  | nil => exact mem_singleton_self _
  | cons a p ih => exact mem_insert_of_mem ih

theorem walk.site_start (hp : walk M x p y) : vertex M x ∈ sites M y p := by
  cases p with
  | nil => exact mem_singleton.mpr (vertex_eq.mpr hp)
  | cons a p => exact mem_insert.mpr (Or.inl (vertex_eq.mpr hp.2.1))

theorem site_repr {u : Set D} (hu : u ∈ sites M y p) :
    ∃ a, u = vertex M a ∧ (a = y ∨ a ∈ p) := by
  induction p with
  | nil => exact ⟨_, mem_singleton.mp hu, Or.inl rfl⟩
  | cons a p ih =>
    rcases mem_insert.mp hu with h | h
    · exact ⟨_, h, Or.inr (by simp)⟩
    · obtain ⟨z, rfl, hz⟩ := ih h
      exact ⟨z, rfl, hz.imp_right (List.mem_cons_of_mem a)⟩

theorem walk.split (hp : walk M x p y) (hz : vertex M z ∈ sites M y p) :
    ∃ l r, p = l ++ r ∧ walk M x l z ∧ walk M z r y := by
  induction p generalizing x with
  | nil =>
    have e := vertex_eq.mp (mem_singleton.mp hz)
    exact ⟨[], [], rfl, SameCycle.trans hp e.symm, e⟩
  | cons a p ih =>
    rcases mem_insert.mp hz with h | h
    · have e := vertex_eq.mp h
      exact ⟨[], _, rfl, hp.2.1.trans e.symm, ⟨hp.1, e, hp.2.2⟩⟩
    · obtain ⟨l, r, hlr, hl, hr⟩ := ih hp.2.2 h
      exact ⟨a :: l, r, by simp [hlr], ⟨hp.1, hp.2.1, hl⟩, hr⟩

def geodesic (M : CombinatorialMap D) (w : D → ℚ) (x : D) (p : List D) (y : D) : Prop :=
  walk M x p y ∧ ∀ q, walk M x q y → total w p ≤ total w q

theorem geodesic.tail (h : geodesic M w x (a::p) y) : geodesic M w (M.rev a) p y := by
  refine ⟨h.1.2.2, fun q hq => ?_⟩
  have hs := h.2 (a::q) ⟨h.1.1, h.1.2.1, hq⟩
  rw [total_cons, total_cons] at hs
  exact le_of_add_le_add_left hs

theorem geodesic.prefix (h : geodesic M w x p y) (hz : vertex M z ∈ sites M y p) :
    ∃ r, links M r ⊆ links M p ∧ geodesic M w x r z := by
  obtain ⟨l, r, rfl, hl, hr⟩ := h.1.split hz
  refine ⟨l, by rw [links_append]; exact subset_union_left, hl, fun q hq => ?_⟩
  have hs := h.2 _ (hq.append hr)
  rw [total_append, total_append] at hs
  exact le_of_add_le_add_right hs

theorem geodesic.back (h : geodesic M w x p y) (hw : Lengths M w) :
    geodesic M w y (p.reverse.map M.rev) x := by
  refine ⟨h.1.backwards, fun q hq => ?_⟩
  rw [h.1.reverse_cost hw, ← hq.reverse_cost hw]
  exact h.2 _ hq.backwards

theorem geodesic.start (hp : geodesic M w x p y) (h : M.SameVertex z x) :
    geodesic M w z p y := ⟨hp.1.start h, fun _ hq => hp.2 _ (hq.start h.symm)⟩

def convex (M : CombinatorialMap D) (w : D → ℚ) (E V : Finset (Set D)) : Prop :=
  ∀ ⦃a b⦄, vertex M a ∈ V → vertex M b ∈ V → ∃ q, links M q ⊆ E ∧ geodesic M w a q b

theorem geodesic.convex (h : geodesic M w x p y) (hw : Lengths M w) :
    convex M w (links M p) (sites M y p) := by
  intro u v hu hv
  induction p generalizing x u v with
  | nil =>
    have he := (vertex_eq.mp (mem_singleton.mp hu)).trans (vertex_eq.mp (mem_singleton.mp hv)).symm
    exact ⟨[], Subset.rfl, he, fun _ hq => hq.cost_nonneg hw⟩
  | cons a p ih =>
    by_cases h1 : vertex M u = vertex M a
    · obtain ⟨q, hq, hg⟩ := h.prefix hv
      exact ⟨q, hq, hg.start ((vertex_eq.mp h1).trans h.1.2.1.symm)⟩
    by_cases h2 : vertex M v = vertex M a
    · obtain ⟨q, hq, hg⟩ := h.prefix hu
      have hb := (hg.start ((vertex_eq.mp h2).trans h.1.2.1.symm)).back hw
      exact ⟨_, by rw [links_back]; exact hq, hb⟩
    obtain ⟨q, hq, hg⟩ := ih h.tail ((mem_insert.mp hu).resolve_left h1)
      ((mem_insert.mp hv).resolve_left h2)
    exact ⟨q, hq.trans (by rw [links_cons]; exact subset_insert _ _), hg⟩

end
end CoopMinimumFaces
