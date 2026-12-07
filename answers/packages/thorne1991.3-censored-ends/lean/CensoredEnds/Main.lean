module

public import CensoredEnds.Defs

@[expose] public section

open scoped BigOperators Topology Matrix.Norms.Operator
open Filter

namespace CensoredEnds

theorem observation_normalization {U V X Y : Type}
    [Fintype U] [Fintype V] [Fintype X] [Fintype Y]
    (p : U × V → ℝ) (left : U → X → ℝ) (right : V → Y → ℝ)
    (hp : ∑ uv, p uv = 1) (hl : ∀ u, ∑ x, left u x = 1) (hr : ∀ v, ∑ y, right v y = 1) :
    ∑ z, observedMass p left right z = 1 := by
  unfold observedMass
  rw [Finset.sum_comm, ← hp]
  apply Finset.sum_congr rfl
  intro uv _
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, hr, mul_one, hl]

theorem row_tails_imply_matrix_tails {S : Type} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (hQ : ∀ i j, 0 ≤ Q i j)
    (hrows : ∀ i, Tendsto (fun k : ℕ => ∑ j, (Q ^ k) i j) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => Q ^ k) atTop (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  exact squeeze_zero (fun k => Matrix.pow_apply_nonneg hQ k i j)
    (fun k => Finset.single_le_sum (fun a _ => Matrix.pow_apply_nonneg hQ k i a)
      (Finset.mem_univ j)) (hrows i)

theorem silent_closure {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    (Q : Matrix S S ℝ) (hQ : ∀ i j, 0 ≤ Q i j)
    (htail : Tendsto (fun k : ℕ => Q ^ k) atTop (𝓝 0)) :
    ∃ C : Matrix S S ℝ, (1 - Q) * C = 1 ∧ C * (1 - Q) = 1 ∧
      ∀ i j, HasSum (fun k : ℕ => (Q ^ k) i j) (C i j) := by
  classical
  have he : ∀ᶠ k : ℕ in atTop, Q ^ k ∈ Metric.ball (0 : Matrix S S ℝ) 1 :=
    htail.eventually (Metric.ball_mem_nhds _ zero_lt_one)
  obtain ⟨n, hn⟩ := he.exists
  have hn' : ‖Q ^ n‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hn
  have hunit : IsUnit (1 - Q ^ n) := (Units.oneSub (Q ^ n) hn').isUnit
  have hcomm : Commute (1 - Q) (∑ k ∈ Finset.range n, Q ^ k) := by
    change (1 - Q) * (∑ k ∈ Finset.range n, Q ^ k) = (∑ k ∈ Finset.range n, Q ^ k) * (1 - Q)
    rw [mul_neg_geom_sum, geom_sum_mul_neg]
  have hu : IsUnit (1 - Q) := (hcomm.isUnit_mul_iff.mp (by simpa only [mul_neg_geom_sum] using hunit)).1
  obtain ⟨u, hu⟩ := hu
  let C : Matrix S S ℝ := ↑u⁻¹
  have hleft : (1 - Q) * C = 1 := by rw [← hu]; exact u.mul_inv
  have hright : C * (1 - Q) = 1 := by rw [← hu]; exact u.inv_mul
  refine ⟨C, hleft, hright, ?_⟩
  have hpartial (k : ℕ) : (∑ l ∈ Finset.range k, Q ^ l) = C * (1 - Q ^ k) := by
    rw [← mul_neg_geom_sum, ← mul_assoc, hright, one_mul]
  have hlimit : Tendsto (fun k : ℕ => ∑ l ∈ Finset.range k, Q ^ l) atTop (𝓝 C) := by
    simp_rw [hpartial]
    have hC : Tendsto (fun _ : ℕ => C) atTop (𝓝 C) := tendsto_const_nhds
    have h1 : Tendsto (fun _ : ℕ => (1 : Matrix S S ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa only [sub_zero, mul_one] using hC.mul (h1.sub htail)
  intro i j
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun k => Matrix.pow_apply_nonneg hQ k i j) _).mpr
  have hentry : Tendsto (fun k : ℕ => (∑ l ∈ Finset.range k, Q ^ l) i j) atTop (𝓝 (C i j)) :=
    ((continuous_id.matrix_elem i j).tendsto C).comp hlimit
  simpa only [Matrix.sum_apply] using hentry

theorem prefix_likelihood_unique {S T : Type} [Fintype S] [DecidableEq S]
    (Q C : Matrix S S ℝ) (B X : Matrix S T ℝ)
    (hleft : (1 - Q) * C = 1) (hright : C * (1 - Q) = 1) :
    X = Q * X + B ↔ X = C * B := by
  have rearrange : X = Q * X + B ↔ (1 - Q) * X = B := by
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_iff_eq_add, add_comm]
  rw [rearrange]
  constructor
  · intro h
    rw [← h, ← Matrix.mul_assoc, hright, Matrix.one_mul]
  · rintro rfl
    rw [← Matrix.mul_assoc, hleft, Matrix.one_mul]

end CensoredEnds
