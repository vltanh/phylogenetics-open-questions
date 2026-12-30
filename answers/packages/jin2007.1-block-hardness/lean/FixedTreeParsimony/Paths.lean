module

public import FixedTreeParsimony.Addresses

set_option autoImplicit false

@[expose] public section

namespace FixedTreeParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

def line (x : Vertex) (w : List Vertex) : Finset Arc := ((x :: w).zip w).toFinset

@[simp] theorem line_nil (x : Vertex) : line x [] = ∅ := by simp [line]

@[simp] theorem line_cons (x y : Vertex) (w : List Vertex) :
    line x (y :: w) = insert (x,y) (line y w) := by simp [line]

theorem line_nodes {x : Vertex} {w : List Vertex} {e : Arc} (h : e ∈ line x w) :
    e.1 ∈ x :: w ∧ e.2 ∈ w := by
  induction w generalizing x with
  | nil => simp at h
  | cons y w ih =>
    simp only [line_cons, mem_insert] at h
    rcases h with rfl | h
    · simp
    · obtain ⟨ha, hb⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb⟩

theorem line_prev {x : Vertex} {w : List Vertex} {y : Vertex} (h : y ∈ w) :
    ∃ z, (z,y) ∈ line x w := by
  induction w generalizing x with
  | nil => simp at h
  | cons z w ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨x,by simp⟩
    obtain ⟨u, hu⟩ := ih (x := z) h
    exact ⟨u,by simp [hu]⟩

theorem line_next {x y : Vertex} {w : List Vertex} {z : Vertex} (h : z ∈ x :: w) :
    ∃ u, (z,u) ∈ line x (w ++ [y]) := by
  induction w generalizing x with
  | nil => simp at h; subst z; exact ⟨y, by simp⟩
  | cons v w ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨v,by simp⟩
    obtain ⟨u, hu⟩ := ih h
    exact ⟨u,by simp [hu]⟩

theorem line_unique {x : Vertex} {w : List Vertex} (h : (x::w).Nodup)
    {e f : Arc} (he : e ∈ line x w) (hf : f ∈ line x w) :
    (e.1 = f.1 ∨ e.2 = f.2) → e = f := by
  induction w generalizing x with
  | nil => simp at he
  | cons y w ih =>
    simp only [line_cons, mem_insert] at he hf
    obtain ⟨hx, hw⟩ := List.nodup_cons.mp h
    have hy := (List.nodup_cons.mp hw).1
    rcases he with rfl|he <;> rcases hf with rfl|hf
    · exact fun _ => rfl
    · obtain ⟨ha,hb⟩ := line_nodes hf
      rintro (ha'|hb')
      · exact (hx (by simpa only [← ha'] using ha)).elim
      · exact (hy (by simpa only [← hb'] using hb)).elim
    · obtain ⟨ha,hb⟩ := line_nodes he
      rintro (ha'|hb')
      · exact (hx (by simpa only [ha'] using ha)).elim
      · exact (hy (by simpa only [hb'] using hb)).elim
    · exact ih hw he hf

theorem line_chain {a : Finset Arc} {x : Vertex} {w : List Vertex} :
    (x::w).IsChain (fun u v => (u,v) ∈ a) ↔ line x w ⊆ a := by
  induction w generalizing x with
  | nil => simp
  | cons y w ih =>
    simp [ih, Finset.insert_subset_iff]

theorem line_source {x y : Vertex} {w : List Vertex} {e : Arc}
    (h : e ∈ line x (w ++ [y])) : e.1 ∈ x :: w := by
  induction w generalizing x with
  | nil => simp at h; simp [h]
  | cons z w ih =>
    simp only [List.cons_append,line_cons,mem_insert] at h
    rcases h with rfl|h
    · simp
    · exact List.mem_cons_of_mem _ (ih h)

theorem line_pass {x y : Vertex} {w : List Vertex} {P : Vertex → Prop}
    (hx : P x) (hc : ∀ e ∈ line x (w ++ [y]), P e.1 → P e.2) : P y := by
  induction w generalizing x with
  | nil => exact hc (x,y) (by simp) hx
  | cons z w ih =>
    exact ih (x := z) (hc (x,z) (by simp) hx)
      (fun e he => hc _ (by simp [he]))

@[simp] theorem internal_line (x y : Vertex) (w : List Vertex) :
    internalVertices (x :: (w ++ [y])) = w.toFinset := by
  simp [internalVertices]

theorem line_path {a : Finset Arc} {x y : Vertex} {w : List Vertex}
    (hn : (x :: (w ++ [y])).Nodup) (hs : line x (w ++ [y]) ⊆ a) :
    directedPath a x y (x :: (w ++ [y])) := by
  refine ⟨rfl, ?_, hn, by simp, line_chain.mpr hs⟩
  exact List.getLast?_concat (l := x :: w)

theorem path_line {a : Finset Arc} {x y : Vertex} {p : List Vertex}
    (h : directedPath a x y p) : ∃ w, p = x :: (w ++ [y]) := by
  obtain ⟨hh, ht, _, hl, _⟩ := h
  obtain ⟨w,rfl⟩ := List.getLast?_eq_some_iff.mp ht
  cases w with
  | nil => simp at hl
  | cons u w =>
    simp at hh
    exact ⟨w,by simp [hh]⟩

@[simp] theorem arc_line {x : Vertex} {w : List Vertex} {e : Arc} :
    usesArc (x :: w) e ↔ e ∈ line x w := by
  simp [usesArc, line]

end
end FixedTreeParsimony
