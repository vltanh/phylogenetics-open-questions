module

public import MedianBarrier.Candidates

@[expose] public section
namespace MedianBarrier

open Finset
open scoped BigOperators

lemma sum_membership {n : ℕ} (S : Finset (Fin n)) (a b : ℕ) :
    (∑ i : Fin n, if i ∈ S then a else b) = a * S.card + b * (n - S.card) := by
  have hS : (∑ i ∈ S, if i ∈ S then a else b) = a * S.card := by
    have hpoint (i : Fin n) (hi : i ∈ S) : (if i ∈ S then a else b) = a := ite_eq_left hi
    rw [sum_congr rfl hpoint]
    simp [Nat.mul_comm]
  have hC : (∑ i ∈ Sᶜ, if i ∈ S then a else b) = b * (n - S.card) := by
    have hpoint (i : Fin n) (hi : i ∈ Sᶜ) : (if i ∈ S then a else b) = b := by
      exact ite_eq_right (mem_compl.mp hi)
    rw [sum_congr rfl hpoint]
    simp [Finset.card_compl, Nat.mul_comm]
  have h := sum_add_sum_compl S (fun i => if i ∈ S then a else b)
  rw [hS, hC] at h
  exact h.symm

@[simp] theorem star_hub_cost {n p : ℕ} (M : ℕ) :
    starCost M ([.hub] : List (Letter n p)) = n * M := by
  simp [starCost, subset_hub_cost]

theorem star_leaf_cost {n p : ℕ} (M : ℕ) (j : Fin n) :
    starCost M ([.leaf j] : List (Letter n p)) = leafCost n M := by
  rw [starCost, subset_leaf_cost]
  simp [leafCost]

theorem star_decoy_cost {n p : ℕ} (M : ℕ) (S : Block n p) :
    starCost M [.decoy S] = decoyCost n p M := by
  simp only [starCost, subsetCost, word_singleton, distance_to_leaf_decoy]
  rw [sum_membership, S.property]
  rfl

lemma leaf_cost_int (n M : ℕ) (hn : 1 ≤ n) (hM : 1 ≤ M) :
    (leafCost n M : ℤ) = 2 * ((M : ℤ) - 1) * ((n : ℤ) - 1) := by
  simp [leafCost, Nat.cast_sub hn, Nat.cast_sub hM]

lemma decoy_cost_int (n p M : ℕ) (hn : p ≤ n) (hM : 1 ≤ M) :
    (decoyCost n p M : ℤ) = 2 * (M : ℤ) * n - ((M : ℤ) + 1) * p := by
  simp [decoyCost, Nat.cast_sub hn, Nat.cast_sub hM]; ring

lemma strict_point_gaps {n p M : ℕ} (hp : 2 ≤ p) (hM : 3 ≤ M)
    (hn : 2 * p + 2 ≤ n) : n * M < leafCost n M ∧ n * M < decoyCost n p M := by
  have hn₆ : 6 ≤ n := by omega
  have hnZ : (6 : ℤ) ≤ n := by exact_mod_cast hn₆
  have hMZ : (3 : ℤ) ≤ M := by exact_mod_cast hM
  have hnP : (2 : ℤ) * p + 2 ≤ n := by exact_mod_cast hn
  have hpZ : (0 : ℤ) ≤ p := by positivity
  have hLprod : 0 ≤ ((M : ℤ) - 3) * ((n : ℤ) - 2) :=
    mul_nonneg (by omega) (by omega)
  have hDprod : 0 < (M : ℤ) * ((n : ℤ) - 2 * p) :=
    mul_pos (by omega) (by omega)
  have hDrest : 0 ≤ ((M : ℤ) - 1) * p := mul_nonneg (by omega) hpZ
  constructor
  · have h : (n : ℤ) * M < (leafCost n M : ℤ) := by
      rw [leaf_cost_int n M (by omega) (by omega)]
      nlinarith
    exact_mod_cast h
  · have h : (n : ℤ) * M < (decoyCost n p M : ℤ) := by
      rw [decoy_cost_int n p M (by omega) (by omega)]
      nlinarith
    exact_mod_cast h

theorem hub_is_unique_global_optimum {n p : ℕ} (M : ℕ) (hM : 3 ≤ M)
    (hp : 2 ≤ p) (hn : 2 * p + 2 ≤ n) (w : List (Letter n p)) :
    n * M ≤ starCost M w ∧ (starCost M w = n * M ↔ w = [.hub]) := by
  have hg := strict_point_gaps hp hM hn
  by_cases hw : w.length = 1
  · obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hw
    cases x with
    | hub => simp
    | leaf i =>
      rw [star_leaf_cost]
      exact ⟨Nat.le_of_lt hg.1, by simp [Nat.ne_of_gt hg.1]⟩
    | decoy S =>
      rw [star_decoy_cost]
      exact ⟨Nat.le_of_lt hg.2, by simp [Nat.ne_of_gt hg.2]⟩
  · have hlow := subset_nonsingleton_lower M (univ : Finset (Fin n)) w hw
    have hlow' : n * (3 * M) ≤ starCost M w := by
      simpa [starCost, gap] using hlow
    have hpos : 0 < n * M := Nat.mul_pos (by omega) (by omega)
    have hstrict : n * M < starCost M w := by nlinarith
    refine ⟨Nat.le_of_lt hstrict, ?_⟩
    constructor
    · intro h; omega
    · intro h; simp [h] at hw

theorem candidate_cost_lower {n p : ℕ} (M : ℕ) (hM : 3 ≤ M)
    (hp : 2 ≤ p) (hn : p ≤ n) (w : List (Letter n p)) (hw : IsCandidate M w) :
    poolCost n p M ≤ starCost M w := by
  obtain ⟨x, hx, rfl⟩ := (candidate_characterization M hM hp hn w).mp hw
  cases x with
  | hub => exact False.elim (hx rfl)
  | leaf i => rw [star_leaf_cost]; exact min_le_left _ _
  | decoy S => rw [star_decoy_cost]; exact min_le_right _ _

theorem candidate_cost_attained {n p : ℕ} (M : ℕ) (hp : 2 ≤ p) (hn : p ≤ n) :
    ∃ w : List (Letter n p), IsCandidate M w ∧ starCost M w = poolCost n p M := by
  by_cases h : leafCost n M ≤ decoyCost n p M
  · let j : Fin n := ⟨0, by omega⟩
    refine ⟨[.leaf j], leaf_is_candidate M (by omega) j, ?_⟩
    rw [star_leaf_cost, poolCost, min_eq_left h]
  · obtain ⟨S, _⟩ := extend_to_block (∅ : Finset (Fin n)) (by simp) hn
    refine ⟨[.decoy S], decoy_is_candidate M hp S, ?_⟩
    rw [star_decoy_cost, poolCost, min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge h))]

theorem exact_pool_optimum {n p : ℕ} (M : ℕ) (hM : 3 ≤ M)
    (hp : 2 ≤ p) (hn : p ≤ n) :
    (∀ w : List (Letter n p), IsCandidate M w → poolCost n p M ≤ starCost M w) ∧
    (∃ w : List (Letter n p), IsCandidate M w ∧ starCost M w = poolCost n p M) := by
  exact ⟨candidate_cost_lower M hM hp hn, candidate_cost_attained M hp hn⟩

end MedianBarrier
