module

public import TripletPareto.Counts
public import TripletPareto.ShapeData

set_option autoImplicit false

@[expose] public section

namespace TripletPareto
noncomputable section
open scoped Classical

variable {r : Nat} {H : Family (Label r)}

theorem bound_list {X : Type} (xs : List X) (f : X → Nat) (m : Nat) (h : ∀ x, f x ≤ m) :
    (xs.map f).sum ≤ m * xs.length ∧
    ((xs.map f).sum = m * xs.length → ∀ x ∈ xs, f x = m) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have am := h a
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,List.mem_cons]
    refine ⟨by omega,?_⟩
    rintro e x (rfl|b)
    · omega
    exact ih.2 (by omega) x b

theorem pull_sum {X : Type} [DecidableEq X] {a : X} (xs : List X) (f : X → Nat) (m : a ∈ xs) :
    (xs.map f).sum = f a + ((xs.erase a).map f).sum := by
  induction xs with
  | nil => simp at m
  | cons x xs ih =>
    by_cases e : x = a
    · simp [e]
    rw [List.erase_cons_tail (by simpa using e)]
    simp only [List.map_cons,List.sum_cons,ih ((List.mem_cons.mp m).resolve_left (Ne.symm e))]
    omega

theorem anchor_top (l : Laminar H) (j : Fin r) : anchor H j ≤ 20 := by
  have b := (projected_bounds l (sectionAt j)).2
  unfold anchor
  omega

theorem main_budget (l : Laminar H) (i j : Fin r) : core H i + anchor H j ≤ 36 := by
  rw [core_independent H i j]
  exact (projected_bounds l (sectionAt j)).1

theorem charge (l : Laminar H) (i j : Fin r) (m : Nat) (h : ∀ k, anchor H k ≤ m) :
    actualScore i H ≤ 36 + m * (r-1) + 3 * (extra r).length ∧
    (actualScore i H = 36 + m * (r-1) + 3 * (extra r).length →
      (∀ k, k ≠ j → anchor H k = m) ∧ preserved H = (extra r).length) := by
  rw [score_formula,liftedScore,pull_sum _ _ (List.mem_finRange j)]
  have b := bound_list ((List.finRange r).erase j) _ m h
  rw [List.length_erase_of_mem (List.mem_finRange j),List.length_finRange] at b
  have a := main_budget l i j
  have p : preserved H ≤ (extra r).length := List.length_filter_le _ _
  refine ⟨by omega,fun e => ⟨?_,by omega⟩⟩
  intro k d
  exact b.2 (by omega) k ((List.mem_erase_of_ne d).mpr (List.mem_finRange k))

/-- `lem:budget` One representative absorbs the fixed part of the score. -/
theorem score_bound (l : Laminar H) (i : Fin r) : actualScore i H ≤ optimumValue r :=
  (charge l i i 20 (anchor_top l)).1

theorem constant_sum {X : Type} (xs : List X) (f : X → Nat) (m : Nat) (h : ∀ x, f x = m) :
    (xs.map f).sum = m * xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons,List.sum_cons,ih,h,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem grown_score {t : Tree} (ht : t ∈ examples) (i : Fin r) :
    actualScore i (grown r t) =
      gain coreRows (mark t) + gain pivotRows (mark t) * r + 3 * (extra r).length := by
  have c : core (grown r t) i = gain coreRows (mark t) := copy_gain ht i _
  have a (j : Fin r) : anchor (grown r t) j = gain pivotRows (mark t) := copy_gain ht j _
  rw [score_formula,liftedScore,c,constant_sum _ _ _ a,List.length_finRange,copy_preserved ht]

theorem witness_example : witness ∈ examples := by decide +kernel

theorem first_example : inputA ∈ examples := by decide +kernel

/-- `lem:attain` The lifted witness attains the upper bound. -/
theorem witness_attains (i : Fin r) : actualScore i (grown r witness) = optimumValue r := by
  rw [grown_score witness_example,show gain coreRows (mark witness) = 16 by decide +kernel,
      show gain pivotRows (mark witness) = 20 by decide +kernel,optimumValue]
  have h := i.isLt
  omega

/-- `lem:avoid` A unanimous input attains the bound for candidates omitting the rival triple. -/
theorem first_attains (i : Fin r) :
    actualScore i (grown r inputA) = ceilingWithout r ∧ ¬ opposes (grown r inputA) := by
  refine ⟨?_,(input_properties i _ (List.mem_map.mpr ⟨inputA,by decide,rfl⟩)).2.2⟩
  rw [grown_score first_example,show gain coreRows (mark inputA) = 17 by decide +kernel,
      show gain pivotRows (mark inputA) = 19 by decide +kernel,ceilingWithout]
  have h := i.isLt
  omega

/-- `thm:maximize` The displayed binary witness maximizes the score over all laminar families. -/
theorem witness_maximizes (i : Fin r) : Maximizes i (grown r witness) := by
  refine ⟨(grown_binary witness_example _).1,fun _ l => ?_⟩
  rw [witness_attains]
  exact score_bound l i

theorem maximal_value (i : Fin r) (m : Maximizes i H) : actualScore i H = optimumValue r := by
  apply Nat.le_antisymm (score_bound m.1 i)
  rw [← witness_attains i]
  exact m.2 _ (witness_maximizes i).1

end
end TripletPareto
