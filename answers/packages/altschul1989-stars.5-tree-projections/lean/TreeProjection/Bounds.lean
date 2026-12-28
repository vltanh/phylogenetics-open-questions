module
public import TreeProjection.Select
public import TreeProjection.Diagonal
public import TreeProjection.Column
import Mathlib.Tactic
@[expose] public noncomputable section
namespace TreeProjection
open Finset
open scoped Classical

variable {V E I : Type}

theorem less_unknown (S : Finset I) (z : I → ℝ) (i : I) (hi : i ∈ S) (hz : z i ≠ 0) :
    (S.filter (fun j => z j = 0)).card < S.card := by
  apply card_lt_card
  exact ⟨filter_subset _ _, fun h => hz (mem_filter.mp (h hi)).2⟩

theorem work_test (pair part root : ℕ) :
    part + root < pair ↔ root < pair ∧ part < pair - root := by
  omega

theorem chain_gain (n m : ℕ) (large : (8^n * (n+1)) < m) (tree : 4 ≤ n) :
    (m+1)^3 + (n-3)*(m+1)^2 < (m/8+1)^n := by
  have val : (m+1)^2 ≤ (m+1)^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have aux : (m+1)^4 ≤ (m+1)^n := Nat.pow_le_pow_right (by omega) tree
  have h8 : (m+1)^n ≤ (8 * (m/8+1))^n := Nat.pow_le_pow_left (by omega) n
  rw [mul_pow] at h8
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (8^n))
  calc
    _ ≤ 8^n * ((n+1)*(m+1)^3) := by
      apply Nat.mul_le_mul_left
      rw [add_mul, one_mul, add_comm]
      exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.sub_le n 3) val) _
    _ < (m+1)^4 := by
      rw [← mul_assoc, pow_succ _ 3, mul_comm ((m+1)^3)]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ ≤ _ := aux.trans h8

variable [Fintype I]

theorem signed_cap (F : Finset E) (S : I → Finset E) (sub : ∀ i, S i ⊆ F)
    (z lo : I → ℝ) (a : E → ℝ) (L B : ℝ) (nn : ∀ i, 0 ≤ z i) (pos : 0 ≤ L)
    (uniform : ∀ e ∈ F, load S z e = L) (ub : cost F a ≤ B)
    (lb : ∀ i, lo i ≤ cost (S i) a) (i : I) :
    z i * cost (S i) a ≤ L * B - Aux lo z i := by
  apply upper_cap z lo _ _ nn lb _ i
  rw [exact_cover F S sub z a L uniform]
  exact mul_le_mul_of_nonneg_left ub pos

theorem dominates (F : Finset E) (S : I → Finset E) (sub : ∀ i, S i ⊆ F)
    (z D : I → ℝ) (a : E → ℝ) (L : ℝ) (nn : ∀ i, 0 ≤ z i)
    (uniform : ∀ e ∈ F, load S z e = L) (lb : ∀ i, cost (S i) a ≤ D i) :
    L * cost F a ≤ ∑ i, z i * D i := by
  rw [← exact_cover F S sub z a L uniform]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (lb i) (nn i)

theorem edge_price (F : Finset E) (S : I → Finset E) (sub : ∀ i, S i ⊆ F)
    (z D : I → ℝ) (a : E → ℝ) (L : ℝ) (nn : ∀ i, 0 ≤ z i) (pos : ∀ e, 0 ≤ a e)
    (cap : ∀ e ∈ F, load S z e ≤ L) (ub : ∀ i, D i ≤ cost (S i) a) :
    (∑ i, z i * D i) ≤ L * cost F a := by
  exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ub i) (nn i)).trans
    (packing F S sub z a L pos cap)

theorem cube (F : Finset E) (S : I → Finset E) (sub : ∀ i, S i ⊆ F)
    (z D : I → ℝ) (a : E → ℝ) (L m r : ℝ) (nn : ∀ i, 0 ≤ z i) (pos : ∀ e, 0 ≤ a e)
    (cap : ∀ e ∈ F, load S z e ≤ L) (ub : ∀ i, D i ≤ cost (S i) a)
    (mass : cost F a ≤ (3/2 + 1/4) * (m+r)) (rad : 8*r ≤ m) (len : 0 < m)
    (pl : 0 < L) : (∑ i, z i * D i) < L * (2*m) := by
  exact lt_of_le_of_lt (edge_price F S sub z D a L nn pos cap ub)
    (mul_lt_mul_of_pos_left (by linarith) pl)


theorem indispensable (z D : I → ℝ) (t : I) (L B Dmax : ℝ)
    (pos : 0 < L) (strict : Dmax < B)
    (without : z t = 0 → (∑ i, z i * D i) ≤ L * Dmax)
    (winner : L * B ≤ ∑ i, z i * D i) : z t ≠ 0 := by
  intro h
  exact (not_le.mpr (mul_lt_mul_of_pos_left strict pos)) (winner.trans (without h))

theorem all_caps (D z lo : I → ℝ) (L B : ℝ) (nn : ∀ i, 0 ≤ z i)
    (lb : ∀ i, lo i ≤ D i) (v : (∑ i, z i * D i) ≤ L * B) (i : I)
    (pos : 0 < z i) : D i ≤ (L * B - Aux lo z i) / z i := by
  rw [le_div_iff₀ pos, mul_comm]
  exact upper_cap z lo D _ nn lb v i

theorem through_value (P : Problem V E) (B : ℝ) (f : V → ℝ)
    (h : Correct P B f) (v : V) (keep : f v ≤ B) :
    IsLeast {r | ∃ a, Through P allCells v a ∧ cost P.edges a = r} (f v) := by
  refine ⟨h.2 v keep, ?_⟩
  rintro _ ⟨a,w,rfl⟩
  rcases le_total (cost P.edges a) B with cap | large
  · exact h.1 v a w cap
  · exact keep.trans large

end TreeProjection
