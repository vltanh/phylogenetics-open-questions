module
public import GapJoin.Sweep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public section
namespace GapJoin

theorem pairs_congr {α β} {f g : α → β → Nat} {xs : List α} {ys : List β}
    (h : ∀ a ∈ xs, ∀ b ∈ ys, f a b = g a b) : pairs f xs ys = pairs g xs ys := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  exact congrArg List.sum (List.map_congr_left (h a ha))

theorem pairs_perm {α β} (f : α → β → Nat) {xs us : List α} {ys vs : List β}
    (px : xs.Perm us) (py : ys.Perm vs) : pairs f xs ys = pairs f us vs := by
  unfold pairs
  refine (px.map _).sum_eq.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  exact (py.map _).sum_eq

private theorem pair_split {α β} (f : α → β → Nat) (x u : List α) (y v : List β) :
    pairs f (x++u) (y++v) = pairs f x y + pairs f x v + pairs f u y + pairs f u v := by
  have add (a : List α) : pairs f a (y++v) = pairs f a y + pairs f a v := by
    induction a with
    | nil => rfl
    | cons b a ih => simp only [pairs_cons_left, List.map_append, List.sum_append, ih]; omega
  rw [show pairs f (x++u) (y++v) = pairs f x (y++v) + pairs f u (y++v) by
    unfold pairs; rw [List.map_append, List.sum_append]]
  change pairs f x (y++v) + pairs f u (y++v) = _
  rw [add, add]
  omega

private abbrev low (mid : Nat) (xs : List Row) := xs.filter (fun x => decide (x.left < mid))
private abbrev high (mid : Nat) (xs : List Row) := xs.filter (fun x => !decide (x.left < mid))

private theorem split_cost (mid : Nat) (xs ys : List Row) :
    pairs domCost xs ys =
      pairs domCost (low mid xs) (low mid ys) + pairs domCost (high mid xs) (high mid ys)
        + pairs rightCost (low mid xs) (high mid ys) := by
  rw [← pairs_perm domCost (List.filter_append_perm _ xs) (List.filter_append_perm _ ys),
    pair_split]
  have lr : pairs domCost (low mid xs) (high mid ys) = pairs rightCost (low mid xs) (high mid ys) := by
    apply pairs_congr
    intro a ha b hb
    simp [low, high] at ha hb
    simp [domCost, Nat.lt_of_lt_of_le ha.2 hb.2]
  have rl : pairs domCost (high mid xs) (low mid ys) = 0 := by
    calc
      _ = pairs (fun _ _ => 0) (high mid xs) (low mid ys) := by
        apply pairs_congr
        intro a ha b hb
        simp [low, high] at ha hb
        simp [domCost, Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_lt hb.2) ha.2)]
      _ = 0 := by simp [pairs]
  change pairs domCost (low mid xs) (low mid ys) + pairs domCost (low mid xs) (high mid ys)
    + pairs domCost (high mid xs) (low mid ys) + pairs domCost (high mid xs) (high mid ys) = _
  rw [lr, rl]
  omega

private theorem halves {lo depth} {xs : List Row} (h : bounded lo (lo+2^(depth+1)) xs) :
    let mid := lo + 2^depth
    bounded lo mid (low mid xs) ∧ bounded mid (mid+2^depth) (high mid xs) := by
  constructor <;> intro x hx
  · simp [low] at hx
    exact ⟨(h _ hx.1).1, hx.2⟩
  · simp [high] at hx
    have upper := (h _ hx.1).2
    rw [pow_succ] at upper
    exact ⟨hx.2, by omega⟩

/-- Exact weighted strict dominance count and an explicit bound on the charged work. -/
theorem solve_spec (depth lo : Nat) (xs ys : List Row)
    (bx : bounded lo (lo+2^depth) xs) (by' : bounded lo (lo+2^depth) ys)
    (sx : Sorted xs) (sy : Sorted ys) :
    (solve depth lo xs ys).1 = pairs domCost xs ys ∧
    (solve depth lo xs ys).2 + 1 ≤ 2*depth*(xs.length+ys.length) + 2^(depth+1) := by
  induction depth generalizing lo xs ys with
  | zero =>
    have allEq : pairs domCost xs ys = pairs (fun _ _ => 0) xs ys := by
      apply pairs_congr
      intro x hx y hy
      have h₁ := bx _ hx
      have h₂ := by' _ hy
      simp only [pow_zero] at h₁ h₂
      have hn : ¬ x.left < y.left := by omega
      simp [domCost, hn]
    rw [allEq]
    simp [solve, pairs]
  | succ depth ih =>
    let mid := lo + 2^depth
    obtain ⟨lv, lc⟩ := ih lo _ _ (halves bx).1 (halves by').1
      (List.Pairwise.filter _ sx) (List.Pairwise.filter _ sy)
    obtain ⟨rv, rc⟩ := ih mid _ _ (halves bx).2 (halves by').2
      (List.Pairwise.filter _ sx) (List.Pairwise.filter _ sy)
    obtain ⟨sv, sc⟩ := sweep_spec (low mid xs) (high mid ys) 0
      (List.Pairwise.filter _ sx) (List.Pairwise.filter _ sy)
    have nx : (low mid xs).length + (high mid xs).length = xs.length := by
      exact List.length_append .. ▸ (List.filter_append_perm _ xs).length_eq
    have ny : (low mid ys).length + (high mid ys).length = ys.length := by
      exact List.length_append .. ▸ (List.filter_append_perm _ ys).length_eq
    change (solve depth lo (low mid xs) (low mid ys)).1 = _ at lv
    change (solve depth lo (low mid xs) (low mid ys)).2 + 1 ≤ _ at lc
    simp only [solve, List.partition_eq_filter_filter]
    constructor
    · change (solve depth lo (low mid xs) (low mid ys)).1
          + (solve depth mid (high mid xs) (high mid ys)).1
          + (sweep (low mid xs) (high mid ys) 0).1 = _
      rw [lv, rv, sv, Nat.zero_mul, Nat.zero_add, ← split_cost]
    · change (solve depth lo (low mid xs) (low mid ys)).2
          + (solve depth mid (high mid xs) (high mid ys)).2
          + (sweep (low mid xs) (high mid ys) 0).2 + xs.length + ys.length + 1 + 1 ≤ _
      have size : (low mid xs).length + (low mid ys).length + ((high mid xs).length + (high mid ys).length)
          = xs.length + ys.length := by omega
      have jobs := Nat.add_le_add lc rc
      rw [← size, pow_succ (2:Nat) (depth+1)]
      change _ + 1 + (_ + 1) ≤
        2*depth*((low mid xs).length + (low mid ys).length) + 2^(depth+1)
        + (2*depth*((high mid xs).length + (high mid ys).length) + 2^(depth+1)) at jobs
      have opBound : (sweep (low mid xs) (high mid ys) 0).2 ≤ xs.length + ys.length := by omega
      rw [Nat.mul_add 2 depth, Nat.add_mul, Nat.mul_add (2*depth)]
      dsimp [mid] at *
      omega

end GapJoin
