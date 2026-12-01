module

public import LSTExtremum.Defs

@[expose] public section

open scoped BigOperators

namespace LSTExtremum

open Cactus

theorem rootGall_le_one (C : Cactus) : rootGall C ≤ 1 := by
  cases C <;> simp [rootGall]

theorem leaves_pos (C : Cactus) : 1 ≤ leaves C := by
  induction C with
  | leaf => simp [leaves]
  | fork a b ha hb => simp only [leaves]; omega
  | gall k c ih =>
    have h : k + 2 ≤ ∑ i, leaves (c i) := by
      calc
        k + 2 = ∑ _i : Fin (k + 2), 1 := by simp
        _ ≤ ∑ i, leaves (c i) := Finset.sum_le_sum fun i _ => ih i
    simp only [leaves]
    omega

/-- The leaf-budget identity for the contracted blob tree. -/
theorem leaf_balance (C : Cactus) :
    leaves C + 2 * triangles C + squares C =
      trees C + 3 * cycles C + excess C + 1 := by
  induction C with
  | leaf => simp [leaves, triangles, squares, trees, cycles, excess]
  | fork a b ha hb =>
    simp only [leaves, triangles, squares, trees, cycles, excess]
    omega
  | gall k c ih =>
    have h : (∑ i, (leaves (c i) + 2 * triangles (c i) + squares (c i))) =
        ∑ i, (trees (c i) + 3 * cycles (c i) + excess (c i) + 1) :=
      Finset.sum_congr rfl (fun i _ => ih i)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, mul_one] at h
    simp only [leaves, triangles, squares, trees, cycles, excess]
    split_ifs <;> omega

/-- The rooted version is sharper by one unless the root is a cycle. -/
theorem cycle_bound_rooted (C : Cactus) :
    cycles C ≤ 2 * trees C + links C + rootGall C := by
  induction C with
  | leaf => simp [cycles, trees, links, rootGall]
  | fork a b ha hb =>
    have hra := rootGall_le_one a
    have hrb := rootGall_le_one b
    simp only [cycles, trees, links, rootGall]
    omega
  | gall k c ih =>
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ih i)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
    change (∑ i, cycles (c i)) + 1 ≤
      2 * (∑ i, trees (c i)) + (∑ i, (links (c i) + rootGall (c i))) + 1
    simp only [Finset.sum_add_distrib]
    omega

theorem cycle_bound (C : Cactus) : cycles C ≤ 2 * trees C + links C + 1 := by
  have h := cycle_bound_rooted C
  have hr := rootGall_le_one C
  omega

/-- A useful strengthened inequality: every forbidden feature costs more
than the largest possible residue of the ceiling bound. -/
theorem deficit_bound (C : Cactus) :
    taxa C + 9 * triangles C + squares C + 13 * excess C + 11 * links C ≤
      7 * deficit C + 5 := by
  have h := leaf_balance C
  have hb := cycle_bound C
  simp only [taxa, deficit]
  omega

/-- The obstruction inequality loses exactly three times the unused
capacity in the cycle-link bound. -/
theorem deficit_gap_identity (C : Cactus) :
    taxa C + 9 * triangles C + squares C + 13 * excess C + 11 * links C +
      3 * (2 * trees C + links C + 1 - cycles C) = 7 * deficit C + 5 := by
  have h := leaf_balance C
  have hb := cycle_bound C
  simp only [taxa, deficit]
  omega

theorem score_deficit (C : Cactus) :
    lstScore C + deficit C = 4 * (taxa C : ℤ) - 10 := by
  have h := leaf_balance C
  have hz : (leaves C : ℤ) + 2 * triangles C + squares C =
      trees C + 3 * cycles C + excess C + 1 := by exact_mod_cast h
  simp only [lstScore, deficit, taxa, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat]
  omega

end LSTExtremum
