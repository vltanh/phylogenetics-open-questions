import Mathlib

noncomputable section

/-!
Weighted Hilbert variance and the global transfer from the spectral map.
All hypotheses on the geometric realization are explicit. No existence of
a concrete tree-space instance is disguised as a theorem hypothesis.
-/

open scoped BigOperators

namespace ApartmentGeodesics

def weightedSquare {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (w : ι → ℝ) (p : ι → E) (z : E) : ℝ := ∑ i, w i * ‖z-p i‖^2

def weightedMetricSquare {ι X : Type*} [Fintype ι] [PseudoMetricSpace X]
    (w : ι → ℝ) (p : ι → X) (z : X) : ℝ := ∑ i, w i * dist z (p i)^2

theorem barycenter_balance {ι E : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] (w : ι → ℝ) (p : ι → E)
    (hW : (∑ i, w i) ≠ 0) :
    (∑ i, w i • p i) = (∑ i, w i) • ((∑ i, w i)⁻¹ • (∑ i, w i • p i)) := by
  rw [smul_smul, mul_inv_cancel₀ hW, one_smul]

/-- The finite weighted variance identity, without any probabilistic assumption. -/
theorem weighted_variance {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : ι → ℝ) (p : ι → E) (mu z : E)
    (hbalance : (∑ i, w i • p i) = (∑ i, w i) • mu) :
    weightedSquare w p z = weightedSquare w p mu +
      (∑ i, w i) * ‖z-mu‖^2 := by
  have hinner (v : E) :
      (∑ i, w i * inner ℝ v (p i)) = (∑ i, w i) * inner ℝ v mu := by
    calc
      _ = inner ℝ v (∑ i, w i • p i) := by
        simp [inner_sum, inner_smul_right]
      _ = inner ℝ v ((∑ i, w i) • mu) := by rw [hbalance]
      _ = _ := by simp [inner_smul_right]
  have hexpand (v : E) : weightedSquare w p v =
      (∑ i, w i) * ‖v‖^2 - 2*((∑ i, w i)*inner ℝ v mu) +
        ∑ i, w i * ‖p i‖^2 := by
    unfold weightedSquare
    simp_rw [norm_sub_sq_real, mul_add, mul_sub]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have htwo : (∑ i, w i * (2*inner ℝ v (p i))) =
        2*(∑ i, w i*inner ℝ v (p i)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [htwo, hinner]
  rw [hexpand z, hexpand mu, norm_sub_sq_real, real_inner_self_eq_norm_sq]
  ring

theorem feature_square_bound {ι X E : Type*} [Fintype ι]
    [PseudoMetricSpace X] [NormedAddCommGroup E]
    (w : ι → ℝ) (p : ι → X) (F : X → E)
    (hw : ∀ i, 0 ≤ w i)
    (hF : ∀ x y, ‖F x-F y‖ ≤ dist x y) (z : X) :
    weightedSquare w (fun i => F (p i)) (F z) ≤ weightedMetricSquare w p z := by
  unfold weightedSquare weightedMetricSquare
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (hw i)
  have h := hF z (p i)
  have ha := norm_nonneg (F z-F (p i))
  have hb : 0 ≤ dist z (p i) := dist_nonneg
  nlinarith

/-- Quantitative global optimality, not merely optimality inside one apartment. -/
theorem global_mean_gap {ι X E : Type*} [Fintype ι]
    [PseudoMetricSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : ι → ℝ) (p : ι → X) (F : X → E) (mean z : X) (mu : E)
    (hw : ∀ i, 0 ≤ w i)
    (hF : ∀ x y, ‖F x-F y‖ ≤ dist x y)
    (hbalance : (∑ i, w i • F (p i)) = (∑ i, w i) • mu)
    (hattain : ∀ i, dist mean (p i) = ‖mu-F (p i)‖) :
    weightedMetricSquare w p mean + (∑ i, w i) * ‖F z-mu‖^2 ≤
      weightedMetricSquare w p z := by
  have hm : weightedMetricSquare w p mean =
      weightedSquare w (fun i => F (p i)) mu := by
    unfold weightedMetricSquare weightedSquare
    exact Finset.sum_congr rfl (fun i _ => by rw [hattain i])
  rw [hm, ← weighted_variance w (fun i => F (p i)) mu (F z) hbalance]
  exact feature_square_bound w p F hw hF z

theorem global_mean_unique {ι X E : Type*} [Fintype ι]
    [PseudoMetricSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : ι → ℝ) (p : ι → X) (F : X → E) (mean z : X) (mu : E)
    (hw : ∀ i, 0 ≤ w i) (hW : 0 < ∑ i, w i)
    (hF : ∀ x y, ‖F x-F y‖ ≤ dist x y) (hinj : Function.Injective F)
    (hbalance : (∑ i, w i • F (p i)) = (∑ i, w i) • mu)
    (hmean : F mean = mu)
    (hattain : ∀ i, dist mean (p i) = ‖mu-F (p i)‖)
    (hmin : weightedMetricSquare w p z ≤ weightedMetricSquare w p mean) :
    z = mean := by
  have hgap := global_mean_gap w p F mean z mu hw hF hbalance hattain
  have hsq : ‖F z-mu‖^2 = 0 := by
    have hprod : (∑ i, w i) * ‖F z-mu‖^2 ≤ 0 := by linarith
    by_contra hn
    have hp : 0 < ‖F z-mu‖^2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hn)
    have hprodpos := mul_pos hW hp
    linarith
  have hz : F z = mu := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  apply hinj
  exact hz.trans hmean.symm

/-- A nonexpansive retraction improves every nondecreasing distance loss. -/
theorem retraction_loss_bound {ι X : Type*} [Fintype ι] [PseudoMetricSpace X]
    (r : X → X) (p : ι → X) (loss : ι → ℝ → ℝ) (z : X)
    (hr : ∀ x y, dist (r x) (r y) ≤ dist x y)
    (hfix : ∀ i, r (p i) = p i) (hloss : ∀ i, Monotone (loss i)) :
    (∑ i, loss i (dist (r z) (p i))) ≤ ∑ i, loss i (dist z (p i)) := by
  apply Finset.sum_le_sum
  intro i hi
  apply hloss i
  simpa only [hfix i] using hr z (p i)

end ApartmentGeodesics

end
