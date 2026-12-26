module
public import QuartetDominance.Defs

public section
open scoped BigOperators
namespace QuartetDominance

theorem signed_triplets (a b c : Fin 4) (hab : a < b) (hbc : b < c)
    (r : Fin 3) :
    (plusShapes.filter (fun t => signature t a b c == r)).length =
      (minusShapes.filter (fun t => signature t a b c == r)).length := by
  revert hab hbc
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases r <;> decide

theorem signed_quartet (r : Fin 3) :
    ((plusShapes.filter (fun t => quartetCode t 0 1 2 3 == r)).length : ℤ) -
      (minusShapes.filter (fun t => quartetCode t 0 1 2 3 == r)).length =
      (if r = 0 then 2 else -1) := by
  fin_cases r <;> decide

theorem five_taxon_block :
    (fiveShapes.filter (fun t => decide (0 ≤ blockScore t))).map blockWord =
      [[0, 0, 0, 0, 0]] := by
  decide

theorem combined_margins {n : ℕ} (w : Weights n) (R : Quad n) (k : Fin 3) :
    (∑ Q : Quad n, ∑ j : Fin 3, w Q j *
      (if Q = R then (if j = k then 2 else -1) else 0)) =
      3 * w R k - ∑ j : Fin 3, w R j := by
  classical
  simp only [Finset.sum_ite_irrel, mul_ite, mul_zero, Finset.sum_const_zero]
  rw [Finset.sum_ite_eq' Finset.univ R, ite_eq_left (Finset.mem_univ R)]
  calc
    (∑ j : Fin 3, (if j = k then w R j * 2 else w R j * -1)) =
        ∑ j : Fin 3, ((if j = k then 3 * w R j else 0) - w R j) := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases equal : j = k
          · simp [equal]
            ring
          · simp [equal]
    _ = 3 * w R k - ∑ j : Fin 3, w R j := by
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ k,
        ite_eq_left (Finset.mem_univ k)]

theorem moment_curve_basis {F : Type} [Field F] (x : Fin 4 → F)
    (distinct : Function.Injective x) : (Matrix.vandermonde x).det ≠ 0 := by
  exact Matrix.det_vandermonde_ne_zero_iff.mpr distinct

theorem realized_rank {n : ℕ} {P : Profile n} {w : Weights n} {b : ℤ}
    (h : realizes P w b) (t : Topology n) :
    achievesMiddle P t ↔ rankedMiddle w t := by
  constructor <;> intro middle Q
  · obtain ⟨lo, hi, hlo, hhi⟩ := middle Q
    refine ⟨lo, hi, ?_, ?_⟩
    · have comp : (frequency P Q lo : ℤ) < frequency P Q (t.val Q) := by exact_mod_cast hlo
      rw [h Q lo, h Q (t.val Q)] at comp
      linarith
    · have comp : (frequency P Q (t.val Q) : ℤ) < frequency P Q hi := by exact_mod_cast hhi
      rw [h Q (t.val Q), h Q hi] at comp
      linarith
  · obtain ⟨lo, hi, hlo, hhi⟩ := middle Q
    refine ⟨lo, hi, ?_, ?_⟩
    · have comp : (frequency P Q lo : ℤ) < frequency P Q (t.val Q) := by
        rw [h Q lo, h Q (t.val Q)]
        linarith
      exact_mod_cast comp
    · have comp : (frequency P Q (t.val Q) : ℤ) < frequency P Q hi := by
        rw [h Q (t.val Q), h Q hi]
        linarith
      exact_mod_cast comp

theorem realized_score_difference {n : ℕ} {P : Profile n} {w : Weights n} {b : ℤ}
    (h : realizes P w b) (s t : Topology n) :
    (score P t : ℤ) - score P s = 3 * (weightedScore w t - weightedScore w s) := by
  classical
  unfold score weightedScore
  push_cast
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro Q _
  rw [h Q (t.val Q), h Q (s.val Q)]
  ring

theorem realized_witness {n : ℕ} {P : Profile n} {w : Weights n} {b : ℤ}
    (h : realizes P w b) (t : Topology n) (code : ∀ Q, t.val Q = 0)
    (middle : rankedMiddle w t) (unique : ∀ s : Topology n, s ≠ t →
      weightedScore w s < weightedScore w t) : witness P := by
  refine ⟨t, code, (realized_rank h t).mpr middle, ?_⟩
  intro s different
  have difference := realized_score_difference h s t
  have strict := unique s different
  have scoreOrder : (score P s : ℤ) < score P t := by linarith
  exact_mod_cast scoreOrder

theorem profile_size_bound (n debt bound : ℕ)
    (hDebt : debt ≤ 3 * (32 * n ^ 5)) (hBound : bound ≤ debt * (2 * n) ^ 12) :
    bound ≤ 393216 * n ^ 17 := by
  calc
    bound ≤ debt * (2 * n) ^ 12 := hBound
    _ ≤ (3 * (32 * n ^ 5)) * (2 * n) ^ 12 := Nat.mul_le_mul_right _ hDebt
    _ = 393216 * n ^ 17 := by ring

end QuartetDominance
