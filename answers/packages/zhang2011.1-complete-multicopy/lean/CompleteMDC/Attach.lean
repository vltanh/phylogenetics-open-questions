module
public import CompleteMDC.Depth
@[expose] public noncomputable section
namespace CompleteMDC
open Finset Real Filter Topology
open scoped Classical

variable {A : Type} [DecidableEq A]

theorem supportGrows (g : Tree A) (l : List (Tree A)) : support g ⊆ support (graft g l) := by
  induction l generalizing g with
  | nil => exact Subset.rfl
  | cons x xs ih =>
    rw [graft]
    exact (show support g ⊆ support (g.fork x) from subset_union_left).trans (ih _)

theorem addition (g : Tree A) (l : List (Tree A)) (C : Finset A)
    (miss : ¬support g ⊆ C) :
    lineages C (graft g l) = lineages C g + load l C := by
  induction l generalizing g with
  | nil => simp [graft,load]
  | cons x xs ih =>
    have no : ¬support g ∪ support x ⊆ C := fun e => miss (subset_union_left.trans e)
    rw [graft,ih (g.fork x) no,lineages,ite_eq_right no]
    simp [load,add_assoc]

theorem graftScore (g s : Tree A) (l : List (Tree A))
    (hit : covers g s) (miss : ∀ C ∈ allEdges s, ¬support g ⊆ C) :
    score (graft g l) s = score g s + edgeSum (load l) s := by
  have step (C) (h : C ∈ allEdges s) :
      lineages C (graft g l) - 1 = lineages C g - 1 + load l C := by
    have t := visible g C (hit C h)
    rw [addition g l C (miss C h)]
    omega
  induction s with
  | leaf => rfl
  | fork a b ia ib =>
    have x (C) (h : C ∈ allEdges a) : C ∈ allEdges (a.fork b) := by simp [allEdges,h]
    have y (C) (h : C ∈ allEdges b) : C ∈ allEdges (a.fork b) := by simp [allEdges,h]
    have lft := ia (fun C h => hit C (x C h)) (fun C h => miss C (x C h))
      (fun C h => step C (x C h))
    have rgt := ib (fun C h => hit C (y C h)) (fun C h => miss C (y C h))
      (fun C h => step C (y C h))
    rw [score,score,edgeSum,lft,rgt,step _ (by simp [allEdges]),step _ (by simp [allEdges])]
    omega

theorem loads (s : Tree A) (l : List (Tree A)) :
    edgeSum (load l) s = (l.map fun g => edgeSum (fun C => lineages C g) s).sum := by
  induction s with
  | leaf =>
    simp [edgeSum]
  | fork x y ix iy =>
    rw [edgeSum,ix,iy]
    clear ix iy
    induction l with
    | nil => simp [load]
    | cons t ts ih =>
      simp only [List.map_cons,List.sum_cons,edgeSum,load] at *
      omega

theorem cherry (s : Tree A) (u v : A) :
    edgeSum (fun C => lineages C (.fork (.leaf u) (.leaf v))) s + depth s {u,v} =
      depth s {u} + depth s {v} := by
  have point (C : Finset A) :
      lineages C (.fork (.leaf u) (.leaf v)) + contains {u,v} C =
      contains {u} C + contains {v} C := by
    by_cases a : u ∈ C <;> by_cases b : v ∈ C <;>
      simp [lineages,contains,support,Finset.insert_subset_iff,a,b]
  unfold depth
  induction s with
  | leaf => rfl
  | fork x y ix iy =>
    simp only [edgeSum]
    have := point (support x)
    have := point (support y)
    omega

end CompleteMDC
