import InversionMoments

open scoped BigOperators
open InversionMoments
namespace InversionMomentsChallenge

theorem interval_character_average (n k length p : ℕ) (sign : Bool)
    (hn : 0 < n) (hLength : 1 ≤ length ∧ 2 * length ≤ n) (hp : p < n) :
    (∑ start ∈ Finset.range n,
      factor (angle n k) (invertPosition n p start length) (invertSign n p start length sign)) /
      (n : ℂ) =
    ((1 - kernel length (angle n k) / n : ℝ) : ℂ) * factor (angle n k) p sign := by
  sorry

theorem exposure_identifiable (L : ℕ) (theta : Fin L → ℝ)
    (hDistinct : Function.Injective (fun i => Real.cos (theta i)))
    (eta zeta : Fin L → ℝ)
    (hMoments : ∀ k, expectedMoment (theta k) eta = expectedMoment (theta k) zeta) :
    eta = zeta := by
  sorry

theorem logarithmic_recovery_bound (L : ℕ) (theta : Fin L → ℝ) (eta : Fin L → ℝ)
    (hEta : ∀ i, 0 ≤ eta i) (inverse : Matrix (Fin L) (Fin L) ℝ)
    (hInv : inverse * design theta = 1)
    (B epsilon floor : ℝ) (hB : rowBound inverse B) (hEpsilon : 0 ≤ epsilon)
    (hSmall : epsilon < Real.exp (-2 * pathHeight eta) / 2)
    (hFloor : 0 < floor ∧ floor ≤ Real.exp (-2 * pathHeight eta) / 2)
    (observed : Fin L → ℂ)
    (hClose : ∀ k, ‖observed k - (expectedMoment (theta k) eta : ℂ)‖ ≤ epsilon) :
    ∀ l : Fin L,
      |max 0 (∑ k : Fin L, inverse l k * clippedLog floor (observed k)) - eta l| ≤
        2 * Real.exp (2 * pathHeight eta) * B * epsilon := by
  let R := Real.exp (2 * pathHeight eta)
  let D := 2 * R * epsilon
  have hr : 0 < R := Real.exp_pos _
  have hd : 0 ≤ D := by unfold D; positivity
  have hlog (x y : ℝ) (hx : 0 < x) (hy : Real.exp (-2 * pathHeight eta) / 2 ≤ y)
      (hxy : x - y ≤ epsilon) : Real.log x - Real.log y ≤ D := by
    have py : 0 < y := lt_of_lt_of_le (by positivity) hy
    rw [← Real.log_div hx.ne' py.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hx py)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ py]
    have hat : D * (Real.exp (-2 * pathHeight eta) / 2) = epsilon := by
      unfold D R
      rw [neg_mul,Real.exp_neg]
      field_simp
    linarith [mul_le_mul_of_nonneg_left hy hd]
  have bound (k : Fin L) : |clippedLog floor (observed k) - intensity (theta k) eta| ≤ D := by
    have hk (j : Fin L) : kernel (j.val + 1) (theta k) ≤ 2 * ((j.val + 1 : ℕ) : ℝ) := by
      unfold kernel
      have h := Finset.sum_le_sum (s := Finset.range (j.val + 1))
        (fun i _ => Real.cos_le_one ((((j.val + 1 : ℕ) : ℝ) - 1 - 2 * (i : ℝ)) * theta k))
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
      linarith
    have he : Real.exp (-2 * pathHeight eta) ≤ expectedMoment (theta k) eta := by
      apply Real.exp_le_exp.mpr
      rw [neg_mul, neg_le_neg_iff]
      unfold intensity pathHeight
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ =>
        (mul_le_mul_of_nonneg_right (hk j) (hEta j)).trans_eq (mul_assoc _ _ _)
    have hp : 0 < expectedMoment (theta k) eta := Real.exp_pos _
    have e := (abs_norm_sub_norm_le (observed k) (expectedMoment (theta k) eta : ℂ)).trans (hClose k)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp] at e
    have hw : Real.exp (-2 * pathHeight eta) / 2 ≤ ‖observed k‖ := by linarith [abs_le.mp e |>.1]
    have up := hlog _ _ (hFloor.1.trans_le (hFloor.2.trans hw)) (show
      Real.exp (-2 * pathHeight eta) / 2 ≤ expectedMoment (theta k) eta by linarith)
      (abs_le.mp e).2
    have lo := hlog _ _ hp hw (by linarith [abs_le.mp e |>.1])
    unfold expectedMoment at up lo
    rw [Real.log_exp] at up lo
    unfold clippedLog
    rw [max_eq_right (hFloor.2.trans hw)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  intro l
  have recover : ∑ k, inverse l k * intensity (theta k) eta = eta l := by
    change (inverse.mulVec ((design theta).mulVec eta)) l = _
    rw [Matrix.mulVec_mulVec, hInv, Matrix.one_mulVec]
  have hsum : |(∑ k, inverse l k * clippedLog floor (observed k)) - eta l| ≤
      2 * Real.exp (2 * pathHeight eta) * B * epsilon := by
    rw [← recover, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ k, |inverse l k| * D := Finset.sum_le_sum fun k _ => by
        rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_left (bound k) (abs_nonneg _)
      _ = (∑ k, |inverse l k|) * D := (Finset.sum_mul _ _ _).symm
      _ ≤ B * D := mul_le_mul_of_nonneg_right (hB l) hd
      _ = _ := by unfold D R; ring
  rcases abs_le.mp hsum with ⟨low, high⟩
  rw [abs_le]
  constructor
  · linarith [le_max_right (0:ℝ) (∑ k, inverse l k * clippedLog floor (observed k))]
  · rw [sub_le_iff_le_add]
    exact max_le (by linarith [hEta l]) (sub_le_iff_le_add.mp high)

end InversionMomentsChallenge
