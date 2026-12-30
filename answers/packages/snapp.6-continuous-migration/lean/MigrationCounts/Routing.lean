module

public import MigrationCounts.RoutingDefs
public import MigrationCounts.Marginal

@[expose] public noncomputable section

namespace MigrationCounts
open Finset

variable {D : Type*} [Fintype D] [DecidableEq D]

omit [Fintype D] in
theorem tally_cons (i : Tag D) (xs : List (Tag D)) : tally (i :: xs) = gain (tally xs) i := by
  funext j
  by_cases h : j = i
  · subst j
    simp [tally, gain]
  · simp [tally, gain, h, Ne.symm h]

theorem tally_items (x : Counts D) : tally (items x) = x := by
  funext j
  rw [tally, items, List.count_flatMap, ← List.sum_toFinset _ (nodup_toList _)]
  simp [List.count_replicate]

theorem size_tally (xs : List (Tag D)) : size (tally xs) = xs.length := by
  induction xs with
  | nil => simp [size, tally]
  | cons i xs ih => rw [tally_cons, size_gain, ih, List.length_cons]

theorem items_length (x : Counts D) : (items x).length = size x := by
  rw [← size_tally, tally_items]

theorem assign_perm (P : Parents D) (f : Payoff D) {xs ys : List (Tag D)}
    (he : xs.Perm ys) (b : Counts D) : assign P f xs b = assign P f ys b := by
  induction he generalizing b with
  | nil => rfl
  | cons i _ h => simp only [assign, h]
  | swap i j xs =>
    simp only [assign, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro d _
    rw [gain_comm, mul_left_comm]
  | trans _ _ ih₁ ih₂ => exact (ih₁ b).trans (ih₂ b)

theorem route_exact (P : Parents D) (f : Payoff D) (xs : List (Tag D)) :
    route P f (tally xs) = assign P f xs 0 := by
  apply assign_perm
  apply List.perm_iff_count.mpr
  exact fun i => congrFun (tally_items (tally xs)) i

theorem join_exact (p : D → D) (f : Payoff D) (x : Counts D) :
    route (joinParents p) f x = f (send p x) := by
  have h : ∀ xs b, assign (joinParents p) f xs b =
      f (b + tally (xs.map fun i => (p i.1, i.2))) := by
    intro xs
    induction xs with
    | nil =>
      have he : tally (D := D) [] = 0 := by ext; simp [tally]
      simp [assign, he]
    | cons i xs ih =>
      intro b
      rw [assign, List.map_cons, tally_cons]
      simp only [ih]
      simp only [joinParents, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
      congr 1
      funext j
      simp only [Pi.add_apply, gain]
      split <;> omega
  rw [route, h, zero_add, send]

theorem size_send (p : D → D) (x : Counts D) : size (send p x) = size x := by
  rw [send, size_tally, List.length_map, items_length]

end MigrationCounts
