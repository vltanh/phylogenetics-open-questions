module
public import AlloppPrior.AgeDefs
public import AlloppPrior.Main

@[expose] public noncomputable section
namespace AlloppPrior
open MeasureTheory ProbabilityTheory
open scoped ENNReal

private lemma scale_exp {c q : ℝ} (hc : 0 ≤ c) (hq : 0 < q) :
    (∫⁻ x : ℝ, if 0 ≤ x then ENNReal.ofReal (c * (q * Real.exp (-(q*x)))) else 0) =
      ENNReal.ofReal c := by
  have h : ∀ x : ℝ, (if 0 ≤ x then ENNReal.ofReal (c * (q * Real.exp (-(q*x)))) else 0) =
      ENNReal.ofReal c * exponentialPDF q x := by
    intro x
    by_cases hx : 0 ≤ x
    · rw [ite_eq_left hx, exponentialPDF_of_nonneg hx, ENNReal.ofReal_mul hc]
    · rw [ite_eq_right hx, exponentialPDF_of_neg (lt_of_not_ge hx), mul_zero]
  simp_rw [h]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_exponentialPDF_eq_one hq, mul_one]

theorem absolute_age_integral {r : ℝ} (hr : 0 < r) (m : ℕ) (b : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    gapMass m (fun xs => c * ageProduct r b xs) =
      ENNReal.ofReal (c * Real.exp (-(r*m*b)) / m.factorial) := by
  induction m generalizing b c with
  | zero => simp [gapMass, ageProduct]
  | succ m ih =>
    rw [gapMass]
    push_cast
    let q := r * ((m : ℝ) + 1)
    have hq : 0 < q := by unfold q; positivity
    let C := c * Real.exp (-(q*b)) / (m+1).factorial
    have hC : 0 ≤ C := by unfold C; positivity
    refine Eq.trans ?_ (scale_exp hC hq)
    apply lintegral_congr
    intro x
    split
    · simp only [ageProduct, ← mul_assoc]
      rw [ih _ (by positivity)]
      congr 1
      unfold q
      rw [Nat.factorial_succ]
      push_cast
      have hE : Real.exp (-(r*(b+x))) * Real.exp (-(r*m*(b+x))) =
          Real.exp (-(r*((m:ℝ)+1)*b)) * Real.exp (-(r*((m:ℝ)+1)*x)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      have hfm : (m.factorial : ℝ) ≠ 0 := by positivity
      have hm : (m:ℝ)+1 ≠ 0 := by positivity
      field_simp
      ring_nf at hE ⊢
      linear_combination c * hE
    · rfl

theorem path_integral {scale a theta : ℝ}
    (hs : 0 < scale) (ha : 0 < a) (htheta : 0 < theta)
    {d t : ℕ} {es : List Event} (he : ValidHistory d t es) {c : ℝ} (hc : 0 ≤ c) :
    gapMass es.length (fun xs => c * pathDensity scale a theta d t es xs) =
      ENNReal.ofReal (c * pathFactor a theta 1 d t es) := by
  induction he generalizing c with
  | stop => simp [gapMass, pathDensity, pathFactor]
  | @step d t e es hd hl tail ih =>
    have hq := totalRate_pos ha htheta hd (legal_nonterminal hl)
    have hrate : 0 < eventRate a theta e := by cases e <;> simp [eventRate, ha, htheta]
    have hp := history_weight_positive tail ha htheta
    have hfac : pathFactor a theta 1 d t (e :: es) =
        eventRate a theta e / totalRate a theta d t *
          pathFactor a theta 1 (nextD d e) (nextT t e) es := by
      cases e <;> simp [pathFactor]
    rw [List.length_cons, gapMass, hfac]
    refine Eq.trans ?_ (scale_exp (by positivity) (mul_pos hs hq))
    apply lintegral_congr
    intro x
    split
    · simp only [pathDensity, ← mul_assoc]
      rw [ih (by positivity)]
      congr 1
      field_simp
    · rfl

theorem prior_integral {scale a theta : ℝ}
    (hs : 0 < scale) (ha : 0 < a) (htheta : 0 < theta)
    (fuel d t : ℕ) (hd : 1 ≤ d) (hf : d + 3 * t ≤ fuel + 1) :
    ((histories fuel d t).map fun es =>
      (gapMass es.length (pathDensity scale a theta d t es)).toReal).sum = 1 := by
  have eq : ((histories fuel d t).map fun es =>
      (gapMass es.length (pathDensity scale a theta d t es)).toReal) =
      (histories fuel d t).map (pathFactor a theta 1 d t) := by
    apply List.map_congr_left
    intro es hes
    have he := enumerated_valid fuel d t hd es hes
    have h := path_integral hs ha htheta he (show (0 : ℝ) ≤ 1 by norm_num)
    simp only [one_mul] at h
    rw [h, ENNReal.toReal_ofReal (history_weight_positive he ha htheta).le]
  rw [eq, history_sum_eq_stepPGF]
  exact history_normalized ha htheta fuel d t hd hf

theorem age_normalized {r : ℝ} (hr : 0 < r) (w : List Event → ℝ)
    (hs : List (List Event)) (hw : ∀ es ∈ hs, 0 ≤ w es)
    (hz : 0 < ageNormalizer w hs) :
    (hs.map fun es => (gapMass es.length (agePrior r w hs es)).toReal).sum = 1 := by
  have heq : (hs.map fun es => (gapMass es.length (agePrior r w hs es)).toReal) =
      hs.map fun es => (1 / ageNormalizer w hs) * ageWeight w es := by
    apply List.map_congr_left
    intro es hes
    have hn := hw es hes
    unfold agePrior
    rw [absolute_age_integral hr _ _ (div_nonneg hn hz.le), ENNReal.toReal_ofReal (by positivity)]
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one, ageWeight]
    ring
  rw [heq, sum_mul_map]
  change 1 / ageNormalizer w hs * ageNormalizer w hs = 1
  field_simp

end AlloppPrior
