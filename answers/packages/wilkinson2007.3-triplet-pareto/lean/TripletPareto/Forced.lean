module

public import TripletPareto.MaxScore

set_option autoImplicit false

@[expose] public section

namespace TripletPareto
noncomputable section
open scoped Classical

variable {r : Nat} {H : Family (Label r)}

theorem zero_summand {X : Type} (xs : List X) (f : X → Nat)
    (e : (xs.map f).sum = 0) : ∀ x ∈ xs, f x = 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons,List.sum_cons] at e
    intro x h
    rcases List.mem_cons.mp h with rfl|m
    · omega
    exact ih (by omega) _ m

theorem included : ∀ q ∈ needed,
    ∃ row ∈ pivotRows, row.1 = q ∧ mark witness q = true := by
  decide +kernel

theorem top_restricts (l : Laminar H) (j : Fin r) (e : anchor H j = 20) :
    ∀ q ∈ needed, Restricts H (sectionAt j) q := by
  intro q h
  obtain ⟨row,p,rfl,w⟩ := included _ h
  have a := (projected_bounds l (sectionAt j)).2
  unfold anchor at e
  have m : missing (projected H (sectionAt j)) = 0 := by omega
  have z := zero_summand _ _ m _ p
  apply of_decide_eq_true
  change projected H (sectionAt j) row.1 = true
  cases v : projected H (sectionAt j) row.1 <;> simp [v,flag,w] at z ⊢

theorem enforces_rival (l : Laminar H) (j : Fin r)
    (h : ∀ q ∈ needed, Restricts H (sectionAt j) q) : opposes H := by
  have a : Shows H (.inl 0) (.inr j) (.inl 1) := h (0,5,1) (by decide)
  have b : Shows H (.inl 2) (.inr j) (.inl 1) := h (2,5,1) (by decide)
  exact combine_show l a (flip_show b)

/-- `thm:margin` Omitting the rival triplet costs at least one unit per additional copy. -/
theorem exclusion_bound (l : Laminar H) (n : ¬ opposes H) (i : Fin r) :
    actualScore i H ≤ ceilingWithout r := by
  have u (j : Fin r) : anchor H j ≤ 19 := by
    have h := anchor_top l j
    by_cases e : anchor H j = 20
    · exact (n (enforces_rival l _ (top_restricts l j e))).elim
    omega
  exact (charge l i i 19 u).1

/-- `cor:margin` The exact loss applies even to the best candidate retaining the unanimous triplet. -/
theorem exact_loss (i : Fin r) :
    ceilingWithout r + (r-1) = optimumValue r ∧
    keeps (grown r inputA) ∧ actualScore i (grown r inputA) = ceilingWithout r ∧
    ∀ K, Laminar K → keeps K → actualScore i K ≤ ceilingWithout r := by
  refine ⟨?_,(input_properties i _ (List.mem_map.mpr ⟨inputA,by decide,rfl⟩)).2.1,
    (first_attains i).1,fun _ l k => exclusion_bound l (incompatible l k) i⟩
  unfold optimumValue ceilingWithout
  omega

/-- `cor:robust` Scores strictly above the exclusion ceiling already force the rival triplet. -/
theorem robust_reversal (l : Laminar H) (i : Fin r)
    (a : optimumValue r < actualScore i H + (r-1)) : opposes H ∧ ¬keeps H := by
  have o : opposes H := by
    apply Classical.byContradiction
    intro n
    have b := exclusion_bound l n i
    have e := (exact_loss i).1
    omega
  exact ⟨o,incompatible l o⟩

theorem other_index (h : 2 ≤ r) (k : Fin r) : ∃ j : Fin r, k ≠ j := by
  by_cases z : k.val = 0
  · exact ⟨⟨1,by omega⟩,fun e => by have := congrArg Fin.val e; simp only at this; omega⟩
  exact ⟨⟨0,by omega⟩,fun e => by have := congrArg Fin.val e; simp only at this; omega⟩

/-- `lem:pinned` At equality every copy attains the anchor maximum and every extra request is met. -/
theorem optimal_pinned (h : 2 ≤ r) (i : Fin r) (m : Maximizes i H) : Pinned H := by
  have eq (j : Fin r) :=
    (charge m.1 i j 20 (anchor_top m.1)).2 (maximal_value i m)
  refine ⟨m.1,?_,preserved_all H (eq i).2⟩
  intro k
  obtain ⟨j,d⟩ := other_index h k
  exact top_restricts m.1 k ((eq j).1 k d)

end
end TripletPareto
