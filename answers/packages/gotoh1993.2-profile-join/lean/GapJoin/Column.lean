module
public import GapJoin.Main
import Mathlib.Algebra.BigOperators.Ring.List
public section
namespace GapJoin

private theorem pair_product {I} (u v : I → Nat) (xs ys : List I) :
    pairs (fun a b => u a * v b) xs ys = (xs.map u).sum * (ys.map v).sum := by
  simp only [pairs, List.sum_map_mul_left, List.sum_map_mul_right]

theorem column_total {I} (c : Col I) (w : I → Nat) (xs ys : List I) :
    gapTotal xs ys w [c] = singleTotal c w xs ys := by
  unfold gapTotal singleTotal columnMass
  rw [← pair_product, ← pair_product, ← pairs_add]
  apply pairs_congr
  intro i _ j _
  cases hi : c i <;> cases hj : c j <;> simp [projection, symbol, hi, hj, runCount]

private theorem swap_cost (a b : Row) : domCost (swap a) (swap b) = domCost a b := by
  unfold domCost rightCost swap
  change (if a.right < b.right then (if a.left < b.left then _ else 0) else 0) = _
  split_ifs <;> rfl

/-- Linear time on one appended column when the two row lists follow the previous shape. -/
theorem column_update {I} (p : List (Col I)) (c : Col I) (w : I → Nat) (xs ys : List I)
    (sx : Sorted (xs.map (columnRow p c w))) (sy : Sorted (ys.map (columnRow p c w))) :
    gapTotal xs ys w (p++[c]) +
        (joinSorted 1 (xs.map (columnRow p c w)) (ys.map (columnRow p c w))).1 =
      gapTotal xs ys w p + singleTotal c w xs ys ∧
    (joinSorted 1 (xs.map (columnRow p c w)) (ys.map (columnRow p c w))).2 + 2 ≤
      4 * (xs.length + ys.length) + 8 := by
  let row := columnRow p c w
  have hb (rs : List I) : bounded 0 (0 + 2^1) (rs.map row) := by
    intro r hr
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
    cases hi : c i <;> simp [row, columnRow, swap, profile, age,List.findIdx_cons,hi]
  obtain ⟨hab,cab⟩ := solve_spec 1 0 _ _ (hb xs) (hb ys) sx sy
  obtain ⟨hba,cba⟩ := solve_spec 1 0 _ _ (hb ys) (hb xs) sy sx
  change _ + (joinSorted 1 (xs.map row) (ys.map row)).1 = _ ∧
    (joinSorted 1 (xs.map row) (ys.map row)).2 + 2 ≤ _
  constructor
  · simp only [joinSorted, hab, hba]
    rw [pairs_flip domCost (xs.map row) (ys.map row), ← pairs_add, pairs_map, ← column_total]
    unfold gapTotal
    rw [← pairs_add, ← pairs_add]
    apply pairs_congr
    intro i _ j _
    simp only [row, columnRow, swap_cost]
    exact pair_join p [c] w i j
  · simp only [joinSorted]
    simp only [List.length_map] at cab cba
    omega

end GapJoin
