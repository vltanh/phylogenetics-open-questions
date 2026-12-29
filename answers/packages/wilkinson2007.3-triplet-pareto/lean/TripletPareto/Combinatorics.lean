module

public import TripletPareto.Counts
public import TripletPareto.ScoreData

set_option autoImplicit false

@[expose] public section

namespace TripletPareto
noncomputable section
open scoped Classical

variable {r : Nat}

def later (xs : List (Fin r)) (i : Fin r) := xs.filter fun j => decide (i < j)

def unitCost (xs : List (Fin r)) (i : Fin r) := 5 + (later xs i).length

def blockCost (xs : List (Fin r)) (i : Fin r) :=
  ((later xs i).map (unitCost xs)).sum

theorem head_later {i : Fin r} {xs : List (Fin r)} (h : ∀ x ∈ xs, i < x) :
    later (i :: xs) i = xs := by
  simp only [later,List.filter_cons,Fin.lt_irrefl,decide_false,Bool.false_eq_true,
    ite_false,List.filter_eq_self,decide_eq_true_eq]
  exact h

theorem tail_later {i j : Fin r} {xs : List (Fin r)} (h : i < j) :
    later (i :: xs) j = later xs j := by
  have n : ¬ j < i := by omega
  simp [later,n]

theorem tail_block {i j : Fin r} {xs : List (Fin r)} (h : i < j) :
    blockCost (i :: xs) j = blockCost xs j := by
  rw [blockCost,tail_later h,blockCost]
  apply congrArg List.sum
  refine List.map_congr_left fun x hx => ?_
  have jx := of_decide_eq_true (List.mem_filter.mp hx).2
  rw [unitCost,unitCost,tail_later (by omega : i < x)]

theorem both_costs (xs : List (Fin r)) (h : xs.Pairwise (· < ·)) :
    (xs.map (unitCost xs)).sum = 5*xs.length + pairs xs.length ∧
    (xs.map (blockCost xs)).sum = 5*pairs xs.length + triples xs.length := by
  induction xs with
  | nil => simp [pairs,triples]
  | cons i xs ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp h
    obtain ⟨c,d⟩ := ih b
    have u : xs.map (unitCost (i :: xs)) = xs.map (unitCost xs) :=
      List.map_congr_left fun j m => by rw [unitCost,unitCost,tail_later (a j m)]
    have v : xs.map (blockCost (i :: xs)) = xs.map (blockCost xs) :=
      List.map_congr_left fun j m => tail_block (a j m)
    constructor
    · rw [List.map_cons,List.sum_cons,u,c,unitCost,head_later a,List.length_cons,pairs]
      omega
    rw [List.map_cons,List.sum_cons,v,d,blockCost,head_later a,u,c,List.length_cons,pairs,triples]
    omega

/-- `lem:size` The common extra requests are indexed by copy pairs with an old label and by copy triples. -/
theorem extra_size (r : Nat) : (extra r).length = 5 * pairs r + triples r := by
  have h := (both_costs _ (List.pairwise_lt_finRange r)).2
  rw [List.length_finRange] at h
  rw [← h]
  simp only [extra,List.length_flatMap,List.length_append,List.length_map,List.length_finRange]
  rfl

end
end TripletPareto
