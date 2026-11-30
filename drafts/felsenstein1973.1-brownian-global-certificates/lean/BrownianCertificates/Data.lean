import BrownianCertificates.Certificates

noncomputable section
open scoped BigOperators
open Matrix

namespace BrownianCertificates

/-- Common shifts of a character do not change the data used by contrast likelihood. -/
theorem meanSquareDistance_shift {U J : Type*} [Fintype J]
    (x : U → J → ℝ) (shift : J → ℝ) (a b : U) :
    meanSquareDistance (fun u j => x u j - shift j) a b = meanSquareDistance x a b := by
  unfold meanSquareDistance
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  ring

theorem meanSquareDistance_nonneg {U J : Type*} [Fintype J]
    (x : U → J → ℝ) (a b : U) : 0 ≤ meanSquareDistance x a b := by
  unfold meanSquareDistance
  exact div_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _) (Nat.cast_nonneg _)

/-- Exact ML branch variance when both ends of every tree edge are observed. -/
theorem edgeScore_max (d t : ℝ) (hd : 0 < d) (ht : 0 < t) :
    edgeScore d t ≤ edgeScore d d := by
  have h := Real.log_le_sub_one_of_pos (div_pos hd ht)
  rw [Real.log_div hd.ne' ht.ne'] at h
  simp only [edgeScore, div_self hd.ne']
  linarith

theorem sum_edgeScore_max {I : Type*} [Fintype I]
    (d t : I → ℝ) (hd : ∀ i, 0 < d i) (ht : ∀ i, 0 < t i) :
    (∑ i, edgeScore (d i) (t i)) ≤ ∑ i, edgeScore (d i) (d i) :=
  Finset.sum_le_sum fun i _ => edgeScore_max _ _ (hd i) (ht i)

/-- The complete objective of an observed-edge basis is separable. -/
theorem basisScore_eq_edgeScore {I : Type*} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (d : I → ℝ) (hd : ∀ i, 0 < d i) :
    basisScore P d = -2 * Real.log P.det + ∑ i, edgeScore (d i) (d i) := by
  simp [basisScore, edgeScore, div_self (hd _).ne', Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]
  ring

/-- Cycle inequalities of an MST give a dimension bound on the path-ratio certificate. -/
theorem path_sum_le_card_mul {I : Type*} [Fintype I]
    (path : Finset I) (d : I → ℝ) (D : ℝ)
    (hD : 0 ≤ D) (hcycle : ∀ e ∈ path, d e ≤ D) :
    (∑ e ∈ path, d e) ≤ (Fintype.card I : ℝ) * D := by
  calc
    (∑ e ∈ path, d e) ≤ ∑ _e ∈ path, D := Finset.sum_le_sum hcycle
    _ = (path.card : ℝ) * D := by simp
    _ ≤ (Fintype.card I : ℝ) * D := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ path) hD

/-- Positive packing plus a path representation gives the formal matrix certificate. -/
theorem path_certificate {I E : Type*} [Fintype I] [Fintype E] [DecidableEq I]
    (P : Matrix I I ℝ) (v : E → I → ℝ) (path : E → Finset I)
    (y : I → ℝ) (D : E → ℝ)
    (hpath : ∀ e i, ((Pᵀ *ᵥ v e) i) ^ 2 = if i ∈ path e then 1 else 0)
    (hpack : ∀ e, (∑ i ∈ path e, y i) ≤ D e) :
    ∀ e, pathEnergy P y (v e) ≤ D e := by
  intro e
  unfold pathEnergy
  simp_rw [hpath e]
  simpa using hpack e

end BrownianCertificates
