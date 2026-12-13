import PenalizedScale.Defs

open scoped BigOperators
open PenalizedScale

noncomputable section

namespace PenalizedScaleChallenge

theorem jc_variance_identity {S : Type} [Fintype S]
    (w z : S → ℝ) (q : ℕ) (hq : 2 ≤ q) (hN : 0 < ∑ i, w i) :
    (∑ i, w i * ∑ a : Fin q, ∑ b : Fin q,
      (jc q (z i) a b-jc q (center w z) a b)^2) /
      ((∑ i, w i)*(q : ℝ)^2) =
    (((q : ℝ)-1)/((∑ i, w i)*(q : ℝ)^2))*varianceSum w z := by
  sorry

theorem cutoff_joint_product {E : Type} [Fintype E]
    (p q : E → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hp : ∀ e, 0 ≤ p e) (hq : ∀ e, t*p e ≤ q e) :
    t^(Fintype.card E) * ∏ e, p e ≤ ∏ e, q e := by
  have h := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun e _ => mul_nonneg ht (hp e)) (fun e _ => hq e)
  simpa [Finset.prod_mul_distrib] using h

theorem equal_patterns_tied {S E : Type} [Fintype S] [Fintype E] [DecidableEq S]
    (w : S → ℝ) (hw : ∀ i, 0 < w i) (ell : S → (E → ℝ) → ℝ)
    (γ u : ℝ) (hγ : 0 < γ) (z : S → E → ℝ)
    (hz : ∀ i, box u (z i))
    (hbest : ∀ x : S → E → ℝ, (∀ i, box u (x i)) →
      penalized w ell γ x ≤ penalized w ell γ z)
    (i j : S) (heq : ell i = ell j) :
    z i = z j := by
  sorry

theorem fixed_center_minorizer {S : Type} [Fintype S]
    (w x z : S → ℝ) (hw : ∀ i, 0 ≤ w i) (hN : 0 < ∑ i, w i)
    (f : S → ℝ → ℝ) (γ : ℝ) (hγ : 0 ≤ γ) :
    (∑ i, w i*f i (x i)) - γ*centeredAt w x (center w z) ≤ centerProfile w f γ x ∧
      (∑ i, w i*f i (z i)) - γ*centeredAt w z (center w z) = centerProfile w f γ z := by
  sorry

theorem mean_fixed_point_optimal {S : Type} [Fintype S]
    (w x d : S → ℝ) (hw : ∀ i, 0 ≤ w i) (hN : 0 < ∑ i, w i)
    (f : S → ℝ → ℝ) (u m γ : ℝ) (hγ : 0 ≤ γ)
    (hx : box u x) (hm : m = center w x)
    (support : ∀ i y, y ∈ Set.Icc 0 u → f i y-f i (x i) ≤ d i*(y-x i))
    (optimal : ∀ i y, y ∈ Set.Icc 0 u →
      (d i-2*γ*(x i-m))*(y-x i) ≤ 0) :
    ∀ y, box u y → centerProfile w f γ y ≤ centerProfile w f γ x := by
  sorry

theorem central_likelihood_affine {q : ℕ} (hq : 2 ≤ q)
    (U V : Fin q → ℝ) (z : ℝ) :
    (∑ a, ∑ b, U a*jc q z a b*V b) =
      z*(∑ a, U a*V a) + (1-z)*(∑ a, U a)*(∑ b, V b)/(q : ℝ) := by
  sorry

theorem affine_scalar_response (u r m γ : ℝ) (hu : 0 ≤ u ∧ u < 1)
    (hr : -1 ≤ r) (hm : m ∈ Set.Icc 0 u) (hγ : 0 < γ) :
    let x := affineResponse u r m γ
    x ∈ Set.Icc 0 u ∧ ∀ y ∈ Set.Icc 0 u,
      Real.log (1+r*y)-γ*(y-m)^2 ≤ Real.log (1+r*x)-γ*(x-m)^2 := by
  sorry

theorem box_support_gap {S : Type} [Fintype S] (w x d : S → ℝ)
    (hw : ∀ i, 0 ≤ w i) (F : (S → ℝ) → ℝ) (u : ℝ)
    (support : ∀ y, box u y → F y-F x ≤ ∑ i, w i*d i*(y i-x i)) :
    ∀ y, box u y → F y ≤ F x+weightedBoxGap w x d u := by
  intro y hy
  rw [add_comm, ← sub_le_iff_le_add]
  refine (support y hy).trans ?_
  unfold weightedBoxGap
  apply Finset.sum_le_sum
  intro i _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hw i)
  rcases le_total 0 (d i) with hd | hd
  · exact le_max_of_le_left (mul_le_mul_of_nonneg_left (by linarith [(hy i).2]) hd)
  · apply le_max_of_le_right
    nlinarith [(hy i).1]

theorem gem_residual_bound (T : ℕ) (hT : 0 < T) (η : ℝ) (hη : 0 < η)
    (F : ℕ → ℝ) (r δ : Fin T → ℝ) (hF : F T ≤ 0)
    (step : ∀ i : Fin T, η*r i/2 ≤ F (i.val+1)-F i.val+δ i) :
    ∃ i : Fin T, r i ≤ 2*(-F 0+∑ j, δ j)/(η*(T : ℝ)) := by
  have ht : 0 < (T : ℝ) := by exact_mod_cast hT
  have nonempty : (Finset.univ : Finset (Fin T)).Nonempty :=
    ⟨⟨0, hT⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, best⟩ := Finset.exists_min_image Finset.univ r nonempty
  refine ⟨i, (le_div_iff₀ (mul_pos hη ht)).mpr ?_⟩
  have summed := Finset.sum_le_sum (s := Finset.univ) (fun j hj =>
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (best j hj) hη.le)
      (by norm_num : (0 : ℝ) ≤ 2)).trans (step j))
  have telescope : (∑ j : Fin T, (F (j.val+1) - F j.val)) = F T - F 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => F (j+1) - F j), Finset.sum_range_sub]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_add_distrib, telescope] at summed
  linarith


end PenalizedScaleChallenge
