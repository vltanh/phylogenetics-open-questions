module

public import CharacterJoins.Defs

public section

open scoped BigOperators
open CharacterJoinsChallenge

namespace CharacterJoins

private theorem transfer_scale {s : ℕ} (edge : Kernel s) (x : Vector s) (c : ℝ) (a : Fin s) :
    transfer edge (fun j => c * x j) a = c * transfer edge x a := by
  unfold transfer
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem likelihood_join_homogeneity {m s : ℕ} (leftEdge rightEdge : Kernel s)
    (left right : Profiles m s) (leftScale rightScale : Fin m → ℝ) :
    joinProfile leftEdge rightEdge (multiplyScale leftScale left) (multiplyScale rightScale right) =
      multiplyScale (fun i => leftScale i * rightScale i)
        (joinProfile leftEdge rightEdge left right) := by
  funext i a
  change transfer leftEdge (fun j => leftScale i * left i j) a *
    transfer rightEdge (fun j => rightScale i * right i j) a =
      leftScale i * rightScale i * (transfer leftEdge (left i) a * transfer rightEdge (right i) a)
  rw [transfer_scale, transfer_scale]
  ring

theorem normalization_aggregates_site_scales {m s : ℕ} (weights : Weights m)
    (leftEdge rightEdge : Kernel s) (left right : Profiles m s)
    (leftScale rightScale localScale : Fin m → ℝ) (hLocal : ∀ i, 0 < localScale i) :
    let raw := joinProfile leftEdge rightEdge left right
    let shape := normalize localScale raw
    joinProfile leftEdge rightEdge (multiplyScale leftScale left) (multiplyScale rightScale right) =
      multiplyScale (fun i => leftScale i * rightScale i * localScale i) shape ∧
    productScale weights (fun i => leftScale i * rightScale i * localScale i) =
      productScale weights leftScale * productScale weights rightScale * productScale weights localScale := by
  dsimp only
  constructor
  · rw [likelihood_join_homogeneity]
    funext i a
    simp only [multiplyScale, CharacterJoinsChallenge.normalize]
    field_simp [(hLocal i).ne']
  · simp only [productScale, mul_pow, Finset.prod_mul_distrib]

theorem same_profile_likelihood_is_monotone {m s : ℕ} (weights : Weights m)
    (rootPrior : Vector s) (edge : Kernel s)
    (outgroup : Signature m s) (profile : Profiles m s) (q q' : ℝ)
    (hPrior : ∀ a, 0 ≤ rootPrior a) (hEdge : ∀ a b, 0 ≤ edge a b)
    (hProfile : ∀ i a, 0 ≤ profile i a) (hOrder : q ≤ q') :
    attachLikelihood weights rootPrior edge outgroup profile q ≤
      attachLikelihood weights rootPrior edge outgroup profile q' := by
  unfold attachLikelihood
  apply mul_le_mul_of_nonneg_right hOrder
  exact Finset.prod_nonneg (fun i _ => pow_nonneg
    (Finset.sum_nonneg fun a _ => mul_nonneg (hPrior a)
      (Finset.sum_nonneg fun b _ => mul_nonneg (hEdge a b) (hProfile i b))) _)

theorem product_probability_perturbation {m : ℕ} (left right : Fin m → ℝ) (delta : ℝ)
    (_hDelta : 0 ≤ delta) (hL : ∀ i, 0 ≤ left i ∧ left i ≤ 1)
    (hR : ∀ i, 0 ≤ right i ∧ right i ≤ 1) (hDistance : ∀ i, |left i - right i| ≤ delta) :
    |(∏ i, left i) - ∏ i, right i| ≤ (m : ℝ) * delta := by
  have hprod (S : Finset (Fin m)) :
      |(∏ i ∈ S, left i) - ∏ i ∈ S, right i| ≤ (S.card : ℝ) * delta := by
    induction S using Finset.induction with
    | empty => simp
    | insert i S hi ih =>
      let x := ∏ j ∈ S, left j
      let y := ∏ j ∈ S, right j
      have hx₀ : 0 ≤ x := Finset.prod_nonneg (fun j _ => (hL j).1)
      have hx₁ : x ≤ 1 := Finset.prod_le_one₀ (fun j _ => (hL j).1) (fun j _ => (hL j).2)
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
      change |left i * x - right i * y| ≤ (↑(S.card + 1) : ℝ) * delta
      rw [show left i * x - right i * y = (left i - right i) * x + right i * (x - y) by ring]
      calc
        _ ≤ |(left i - right i) * x| + |right i * (x - y)| := abs_add_le _ _
        _ ≤ delta + (S.card : ℝ) * delta := by
          rw [abs_mul, abs_mul, abs_of_nonneg hx₀, abs_of_nonneg (hR i).1]
          exact add_le_add
            ((mul_le_of_le_one_right (abs_nonneg _) hx₁).trans (hDistance i))
            ((mul_le_of_le_one_left (abs_nonneg _) (hR i).2).trans ih)
        _ = _ := by push_cast; ring
  simpa using hprod Finset.univ

end CharacterJoins
