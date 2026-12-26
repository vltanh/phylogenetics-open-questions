module
public import GapJoin.Column
public section

namespace GapJoinChallenge
open GapJoin

theorem first_direction {I} (cs : List (Col I)) (i j : I) :
    (projection cs i j).headD .eq = rankDir (age cs i) (age cs j) := by
  exact GapJoin.first_direction cs i j

theorem pair_join {I} (p s : List (Col I)) (wt : I → Nat) (i j : I) :
    wt i * wt j * runCount .eq (projection (p++s) i j) +
      (domCost (profile id p s wt i) (profile id p s wt j)
        + domCost (profile id p s wt j) (profile id p s wt i)) =
      wt i * wt j * runCount .eq (projection p i j) + wt i * wt j * runCount .eq (projection s i j) := by
  exact GapJoin.pair_join p s wt i j

theorem sweep_spec (xs ys : List Row) (seen : Nat) (sx : Sorted xs) (sy : Sorted ys) :
    (sweep xs ys seen).1 = seen * mass ys + pairs rightCost xs ys ∧
    (sweep xs ys seen).2 ≤ xs.length + ys.length := by
  exact GapJoin.sweep_spec xs ys seen sx sy

theorem solve_spec (depth lo : Nat) (xs ys : List Row)
    (bx : bounded lo (lo+2^depth) xs) (by' : bounded lo (lo+2^depth) ys)
    (sx : Sorted xs) (sy : Sorted ys) :
    (solve depth lo xs ys).1 = pairs domCost xs ys ∧
    (solve depth lo xs ys).2 + 1 ≤ 2*depth*(xs.length+ys.length) + 2^(depth+1) := by
  exact GapJoin.solve_spec depth lo xs ys bx by' sx sy

theorem join_spec (depth : Nat) (xs ys : List Row) (hx : bounded 0 (2^depth) xs)
    (hy : bounded 0 (2^depth) ys) :
    (join depth xs ys).1 = pairs (fun a b => domCost a b + domCost b a) xs ys ∧
    (join depth xs ys).2 + 2 ≤ 4*depth*(xs.length+ys.length) + 2^(depth+2) := by
  exact GapJoin.join_spec depth xs ys hx hy

theorem compress {I} (ids : List I) (f : I → Nat) :
    ∃ rank : Nat → Nat, (∀ i ∈ ids, rank (f i) < ids.length) ∧
      ∀ i ∈ ids, ∀ j ∈ ids, rank (f i) < rank (f j) ↔ f i < f j := by
  exact GapJoin.compress ids f

theorem gap_join {I} (p s : List (Col I)) (xs ys : List I) (rank : Nat → Nat)
    (weights : I → Nat) (depth : Nat)
    (hr : ∀ i ∈ xs++ys, ∀ j ∈ xs++ys, rank (age p.reverse i) < rank (age p.reverse j) ↔
      age p.reverse i < age p.reverse j)
    (hb : ∀ i ∈ xs++ys, rank (age p.reverse i) < 2^depth) :
    gapTotal xs ys weights (p++s) +
      (join depth (xs.map (profile rank p s weights)) (ys.map (profile rank p s weights))).1 =
    gapTotal xs ys weights p + gapTotal xs ys weights s := by
  exact GapJoin.gap_join p s xs ys rank weights depth hr hb

theorem rank_work (xs ys : List Row) (n : Nat) (hn : n = xs.length + ys.length)
    (hx : bounded 0 n xs) (hy : bounded 0 n ys) :
    (join (Nat.log 2 n + 1) xs ys).2 + 2 ≤
      4*(Nat.log 2 n + 1)*n + 8*(max 1 n) := by
  exact GapJoin.rank_work xs ys n hn hx hy

theorem column_total {I} (c : Col I) (w : I → Nat) (xs ys : List I) :
    gapTotal xs ys w [c] = singleTotal c w xs ys := by
  exact GapJoin.column_total c w xs ys

theorem column_update {I} (p : List (Col I)) (c : Col I) (w : I → Nat) (xs ys : List I)
    (sx : Sorted (xs.map (columnRow p c w))) (sy : Sorted (ys.map (columnRow p c w))) :
    gapTotal xs ys w (p++[c]) +
        (joinSorted 1 (xs.map (columnRow p c w)) (ys.map (columnRow p c w))).1 =
      gapTotal xs ys w p + singleTotal c w xs ys ∧
    (joinSorted 1 (xs.map (columnRow p c w)) (ys.map (columnRow p c w))).2 + 2 ≤
      4 * (xs.length + ys.length) + 8 := by
  exact GapJoin.column_update p c w xs ys sx sy

end GapJoinChallenge
