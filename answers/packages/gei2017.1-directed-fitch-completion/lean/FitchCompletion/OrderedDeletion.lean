module

public import FitchCompletion.Arrangement
public import FitchCompletion.OrderDefs

@[expose] public section

namespace FitchCompletion

open Finset
variable {n : ℕ} {G : Matrix n} {x y : Vertex n}

/-- `lem:sum` Positive differences give ordinary undirected edge lengths. -/
theorem wire_cost (h : Undirected G) (p : Layout n) :
    lengthSum G p = ∑ i, ∑ j, wire G p i j := by
  have pair (i j : Fin n) :
      increment G p i j + increment G p j i = wire G p i j + wire G p j i := by
    unfold increment wire
    rw [h.2 j i]
    rcases lt_trichotomy i j with lt|rfl|lt
    · have ne := not_lt_of_ge lt.le
      split_ifs <;> grind
    · simp
    · have ne := not_lt_of_ge lt.le
      split_ifs <;> grind
  have eq : lengthSum G p + (∑ i, ∑ j, increment G p j i) =
      (∑ i, ∑ j, wire G p i j) + (∑ i, ∑ j, wire G p j i) := by
    unfold lengthSum
    simp only [← sum_add_distrib,pair]
  rw [sum_comm (f := fun i j => increment G p j i),
    sum_comm (f := fun i j => wire G p j i)] at eq
  unfold lengthSum at eq ⊢
  omega

/-- `thm:delete` Unit arc deletion is equivalent on these inputs to the minimum linear arrangement threshold. -/
theorem linear_iff (G : Matrix n) (h : Undirected G) (k : ℕ) :
    Deletion (deletionInput G) (fixedCost G + k) ↔ linearArrangement G k := by
  rw [deletion_iff _ h.1]
  unfold arrangement linearArrangement
  exact exists_congr (fun p => by rw [wire_cost h p])

variable {V : Type} {F H : Digraph V}

/-- `thm:oriented` Oriented inputs have comparable nonarc reachability. -/
theorem oriented_comparable (h : Oriented F) : Comparable F := by
  intro a b
  by_cases ha : F a b
  · exact .inr (.single (h a b ha))
  · exact .inl (.single ha)

theorem closed_sub (F : Digraph V) : Included (closedGraph F) F := by
  intro a b h
  by_contra absent
  exact h (.single absent)

/-- `lem:closure` Every Fitch subgraph is contained in the complement of nonarc reachability. -/
theorem largest_sub (ok : Fitch H) (sub : Included H F) :
    Included H (closedGraph F) := by
  have loop (a : V) : ¬H a a := by
    obtain ⟨T,hT⟩ := ok
    exact fun h => ((hT _ _).mp h).1 rfl
  have path (a b : V) (p : nonarcPath F a b) : ¬H a b := by
    induction p with
    | refl => exact loop _
    | tail _ e ih => exact missing_trans ok ih (fun arc => e (sub _ _ arc))
  exact fun a b arc p => path a b p arc

variable [Fintype V]

/-- `lem:closure` Comparable nonarc reachability gives a marked-tree realization. -/
theorem closed_fitch (h : Comparable F) : Fitch (closedGraph F) := by
  classical
  let D (x : V) := univ.filter fun y => nonarcPath F x y
  let r (x : V) := (D x).card
  have mono (x y : V) (p : nonarcPath F x y) : D y ⊆ D x := by
    intro z hz
    exact mem_filter.mpr ⟨mem_univ _,Relation.ReflTransGen.trans p (mem_filter.mp hz).2⟩
  obtain ⟨T,a⟩ := spine_prescribed r (fun _ => true)
  refine ⟨T,fun x y => ?_⟩
  rw [a]
  constructor
  · intro absent
    refine ⟨fun e => absent (e ▸ Relation.ReflTransGen.refl),fun _ => ?_⟩
    apply card_lt_card
    refine ⟨mono _ _ ((h x y).resolve_left absent),fun no => absent ?_⟩
    exact (mem_filter.mp (no (mem_filter.mpr ⟨mem_univ y,.refl⟩))).2
  · intro arc p
    exact (not_lt_of_ge (card_le_card (mono _ _ p))) (arc.2 rfl)

/-- `thm:oriented` Exact deletion threshold under this comparability condition. -/
theorem ordered_deletion (F : Digraph V) (h : Comparable F) (k : ℕ) :
    Deletion F k ↔ deletions F (closedGraph F) ≤ k := by
  constructor
  · rintro ⟨H,ok,sub,cost⟩
    exact (deletion_monotone _ (largest_sub ok sub)).trans cost
  · exact fun cost => ⟨_,closed_fitch h,closed_sub F,cost⟩

end FitchCompletion
