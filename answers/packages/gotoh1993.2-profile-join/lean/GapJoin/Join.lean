module
public import GapJoin.Dominance
import Mathlib.Tactic.Ring
public section
namespace GapJoin

theorem pairs_flip {α β} (f : β → α → Nat) (xs : List α) (ys : List β) :
    pairs f ys xs = pairs (fun a b => f b a) xs ys := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    rw [pairs_cons_right, pairs_cons_left, ih]

theorem pairs_add {α β} (f g : α → β → Nat) (xs : List α) (ys : List β) :
    pairs (fun x y => f x y + g x y) xs ys = pairs f xs ys + pairs g xs ys := by
  simp only [pairs, List.sum_map_add]

theorem pairs_map {α β γ δ} (f : γ → δ → Nat) (u : α → γ) (v : β → δ)
    (xs : List α) (ys : List β) :
    pairs f (xs.map u) (ys.map v) = pairs (fun a b => f (u a) (v b)) xs ys := by
  simp [pairs, List.map_map, Function.comp_def]

private theorem ordered_sorted (xs : List Row) : Sorted (ordered xs) := by
  have h := List.pairwise_mergeSort (le := fun a b : Row => decide (a.right ≤ b.right))
    (fun a b c hab hbc => by simpa using (of_decide_eq_true hab).trans (of_decide_eq_true hbc))
    (fun a b => by simpa using Nat.le_total a.right b.right) xs
  simpa [Sorted, ordered] using h

theorem join_spec (depth : Nat) (xs ys : List Row) (hx : bounded 0 (2^depth) xs)
    (hy : bounded 0 (2^depth) ys) :
    (join depth xs ys).1 = pairs (fun a b => domCost a b + domCost b a) xs ys ∧
    (join depth xs ys).2 + 2 ≤ 4*depth*(xs.length+ys.length) + 2^(depth+2) := by
  have sortedBound (rs : List Row) (h : bounded 0 (2^depth) rs) :
      bounded 0 (0+2^depth) (ordered rs) := by
    intro r hr
    simpa only [Nat.zero_add] using h r ((List.mergeSort_perm _ _).mem_iff.mp hr)
  obtain ⟨hab,cab⟩ := solve_spec depth 0 _ _ (sortedBound _ hx) (sortedBound _ hy)
    (ordered_sorted xs) (ordered_sorted ys)
  obtain ⟨hba,cba⟩ := solve_spec depth 0 _ _ (sortedBound _ hy) (sortedBound _ hx)
    (ordered_sorted ys) (ordered_sorted xs)
  constructor
  · simp only [join, hab, hba, pairs_add]
    unfold ordered
    rw [pairs_perm domCost (List.mergeSort_perm xs _) (List.mergeSort_perm ys _),
      pairs_perm domCost (List.mergeSort_perm ys _) (List.mergeSort_perm xs _), pairs_flip domCost xs ys]
  · simp only [ordered, List.length_mergeSort] at cab cba
    rw [Nat.add_comm ys.length xs.length] at cba
    simp only [join, ordered]
    rw [pow_succ (2:Nat) (depth+1)]
    have h₁ : 4 * depth * (xs.length + ys.length) = 2*(2*depth*(xs.length+ys.length)) := by ring
    rw [h₁]
    omega

/-- Boundary directions read directly from the stripped pair projection. -/
theorem first_direction {I} (cs : List (Col I)) (i j : I) :
    (projection cs i j).headD .eq = rankDir (age cs i) (age cs j) := by
  induction cs with
  | nil => simp [projection, age, rankDir]
  | cons col cs ih =>
    cases hi : col i <;> cases hj : col j <;>
      simp_all [projection, age, List.findIdx_cons, symbol, rankDir]

private theorem initial_gap (q : Ordering) (xs : List Ordering) :
    runCount q xs + sameGap q (xs.headD .eq) = runCount .eq xs := by
  cases xs with
  | nil => cases q <;> rfl
  | cons x xs => cases q <;> cases x <;> simp [runCount, sameGap, List.headD, Nat.add_comm]

private theorem runs_append (q : Ordering) (xs ys : List Ordering) :
    runCount q (xs++ys) = runCount q xs + runCount (xs.getLastD q) ys := by
  induction xs generalizing q with
  | nil => simp [runCount]
  | cons x xs ih => simp only [List.cons_append, runCount, ih, List.getLastD_cons, Nat.add_assoc]

private theorem scalar (a b c d : Nat) (u v : Nat) :
    u*v*sameGap (rankDir a b) (rankDir c d) =
      domCost ⟨a,c,u⟩ ⟨b,d,v⟩ + domCost ⟨b,d,v⟩ ⟨a,c,u⟩ := by
  unfold rankDir domCost rightCost sameGap
  change _ = (if a < b then (if c < d then u*v else 0) else 0) +
    (if b < a then (if d < c then v*u else 0) else 0)
  split_ifs <;> simp_all [Nat.mul_comm] <;> omega

/-- The join correction for every pair of concrete columns, expressed in boundary ages. -/
theorem pair_join {I} (p s : List (Col I)) (wt : I → Nat) (i j : I) :
    wt i * wt j * runCount .eq (projection (p++s) i j) +
      (domCost (profile id p s wt i) (profile id p s wt j)
        + domCost (profile id p s wt j) (profile id p s wt i)) =
      wt i * wt j * runCount .eq (projection p i j) + wt i * wt j * runCount .eq (projection s i j) := by
  have first := first_direction s i j
  have last := first_direction p.reverse i j
  have rev : projection p.reverse i j = (projection p i j).reverse := by simp [projection]
  have hrev (as : List Ordering) : as.reverse.headD .eq = as.getLastD .eq := by
    rw [List.headD_eq_head?_getD, ← List.getLast?_eq_head?_reverse, List.getLastD_eq_getLast?]
  rw [rev, hrev] at last
  have adj := initial_gap ((projection p i j).getLastD .eq) (projection s i j)
  rw [first] at adj
  nth_rw 2 [last] at adj
  have h := congrArg (fun t => wt i * wt j * t) adj
  simp only [projection, List.filterMap_append]
  rw [runs_append]
  simp only [Nat.mul_add] at h ⊢
  simp only [profile, id_eq]
  rw [← scalar]
  change _ + wt i * wt j * runCount ((projection p i j).getLastD .eq) (projection s i j) + _ = _
  rw [Nat.add_assoc]
  exact congrArg (_ + ·) h

end GapJoin
