import WeightCertificates.Main

namespace WeightCertificatesChallenge

open WeightCertificates
open scoped BigOperators

theorem rowBound_formula (lo hi : Row) (a b : Fin 3) (hab : a ≠ b) :
    rowBound lo hi a b = comparison (lo a) (hi b)
      (otherEndpoint (lo a) (hi b) (lo (third a b)) (hi (third a b))) := by
  exact WeightCertificates.rowBound_formula lo hi a b hab

theorem normalized_row_sharp (lo hi : Row) (hbox : PositiveBox lo hi) (a b : Fin 3) :
    (∀ r, Inside lo hi r → weight r b - weight r a ≤ rowBound lo hi a b) ∧
      (Inside lo hi (rowWitness lo hi a b) ∧
       weight (rowWitness lo hi a b) b - weight (rowWitness lo hi a b) a =
         rowBound lo hi a b) := by
  exact WeightCertificates.normalized_row_sharp lo hi hbox a b

theorem advantage_le {Q T : Type*} [Fintype Q]
    (view : T → Q → Fin 3) (lo hi : Q → Row)
    (hbox : ∀ q, PositiveBox (lo q) (hi q)) (target t : T)
    (r : Q → Row) (hr : Feasible lo hi r) :
    score view r t - score view r target ≤ boundScore view lo hi target t := by
  exact WeightCertificates.advantage_le view lo hi hbox target t r hr

theorem advantage_attained {Q T : Type*} [Fintype Q]
    (view : T → Q → Fin 3) (lo hi : Q → Row)
    (hbox : ∀ q, PositiveBox (lo q) (hi q)) (target t : T) :
    ∃ r, Feasible lo hi r ∧
      score view r t - score view r target = boundScore view lo hi target t := by
  exact WeightCertificates.advantage_attained view lo hi hbox target t

theorem robust_unique_iff {Q T : Type*} [Fintype Q]
    (C : Finset T) (view : T → Q → Fin 3) (lo hi : Q → Row)
    (hbox : ∀ q, PositiveBox (lo q) (hi q)) (target : T) (_htarget : target ∈ C) :
    RobustUnique C view lo hi target ↔
      ∀ t ∈ C, t ≠ target → boundScore view lo hi target t < 0 := by
  exact WeightCertificates.robust_unique_iff C view lo hi hbox target _htarget

theorem robust_optimal_iff {Q T : Type*} [Fintype Q]
    (C : Finset T) (view : T → Q → Fin 3) (lo hi : Q → Row)
    (hbox : ∀ q, PositiveBox (lo q) (hi q)) (target : T) (_htarget : target ∈ C) :
    RobustOptimal C view lo hi target ↔
      ∀ t ∈ C, boundScore view lo hi target t ≤ 0 := by
  exact WeightCertificates.robust_optimal_iff C view lo hi hbox target _htarget

theorem row_shift {Q T : Type*} [Fintype Q]
    (view : T → Q → Fin 3) (w : Q → Fin 3 → ℝ) (offset : Q → ℝ) (t : T) :
    linearScore view (fun q j => w q j + offset q) t =
      linearScore view w t + ∑ q, offset q := by
  exact WeightCertificates.row_shift view w offset t

theorem pointwise_certificate {Q T : Type*} [Fintype Q]
    (view : T → Q → Fin 3) (w : Q → Fin 3 → ℝ) (target t : T)
    (hweak : ∀ q, w q (view t q) ≤ w q (view target q))
    (hstrict : ∃ q, w q (view t q) < w q (view target q)) :
    linearScore view w t < linearScore view w target := by
  exact WeightCertificates.pointwise_certificate view w target t hweak hstrict

theorem transformed_scores_prefer {Q T : Type*} [Fintype Q]
    (view : T → Q → Fin 3) (s : Q → Row) (f : Q → ℝ → ℝ) (target t : T)
    (hpos : ∀ q j, 0 < f q (s q j))
    (hanti : ∀ q, StrictAntiOn (f q) (Set.range (s q)))
    (hmin : ∀ q j, j ≠ view target q → s q (view target q) < s q j)
    (hdiff : ∃ q, view t q ≠ view target q) :
    score view (fun q j => f q (s q j)) t <
      score view (fun q j => f q (s q j)) target := by
  exact WeightCertificates.transformed_scores_prefer view s f target t hpos hanti hmin hdiff

end WeightCertificatesChallenge
