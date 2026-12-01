import DSelection.FiniteLoci

open scoped BigOperators
open DSelection
namespace DSelectionChallenge

theorem pattern_factorization {a h b x z : ℝ} (hw : meanFitness a h b x ≠ 0) :
    abba a h b x z = exposure a h b x z * derived h b x ∧
    baba a h b x z = exposure a h b x z * ancestral a h x := by
  apply DSelection.pattern_factorization <;> assumption

theorem local_contrast {a h b x z : ℝ} (ha : 0 < a) (hh : 0 < h) (hb : 0 < b)
    (hx : 0 < x) (hx1 : x < 1) (hz : 0 < z) :
    contrast (abba a h b x z) (baba a h b x z) = localD a h b x := by
  apply DSelection.local_contrast <;> assumption

theorem finite_spectrum_reduction {ι : Type*} (s : Finset ι) (a h b : ℝ)
    (x t : ι → ℝ) :
    contrast (∑ i ∈ s, t i * derived h b (x i))
      (∑ i ∈ s, t i * ancestral a h (x i)) =
    momentD a h b (∑ i ∈ s, t i * (1 - x i)) (∑ i ∈ s, t i * x i) := by
  apply DSelection.finite_spectrum_reduction <;> assumption

theorem physical_spectrum_reduction {ι : Type*} (s : Finset ι) (a h b : ℝ)
    (x z w : ι → ℝ) (hw : ∀ i ∈ s, meanFitness a h b (x i) ≠ 0) :
    contrast (∑ i ∈ s, w i * abba a h b (x i) (z i))
      (∑ i ∈ s, w i * baba a h b (x i) (z i)) =
    momentD a h b
      (∑ i ∈ s, (w i * exposure a h b (x i) (z i)) * (1 - x i))
      (∑ i ∈ s, (w i * exposure a h b (x i) (z i)) * x i) := by
  apply DSelection.physical_spectrum_reduction <;> assumption

theorem spectrum_moments_pos {ι : Type*} (s : Finset ι) (x t : ι → ℝ)
    (hx : ∀ i ∈ s, 0 < x i ∧ x i < 1) (ht : ∀ i ∈ s, 0 ≤ t i)
    (he : ∃ i ∈ s, 0 < t i) :
    0 < (∑ i ∈ s, t i * (1 - x i)) ∧ 0 < (∑ i ∈ s, t i * x i) := by
  apply DSelection.spectrum_moments_pos <;> assumption

theorem endpoint_gaps {a h b U V : ℝ} (ha : 0 < a) (hh : 0 < h) (hb : 0 < b)
    (hU : 0 < U) (hV : 0 < V) :
    momentD a h b U V - leftEnd a h =
      2 * (a * b - h^2) * V / (((h + a) * U + (b + h) * V) * (h + a)) ∧
    rightEnd h b - momentD a h b U V =
      2 * (a * b - h^2) * U / ((b + h) * ((h + a) * U + (b + h) * V)) := by
  apply DSelection.endpoint_gaps <;> assumption

theorem bounds_increasing {a h b U V : ℝ} (ha : 0 < a) (hh : 0 < h) (hb : 0 < b)
    (hU : 0 < U) (hV : 0 < V) (hdet : h^2 < a * b) :
    leftEnd a h < momentD a h b U V ∧ momentD a h b U V < rightEnd h b := by
  apply DSelection.bounds_increasing <;> assumption

theorem bounds_decreasing {a h b U V : ℝ} (ha : 0 < a) (hh : 0 < h) (hb : 0 < b)
    (hU : 0 < U) (hV : 0 < V) (hdet : a * b < h^2) :
    rightEnd h b < momentD a h b U V ∧ momentD a h b U V < leftEnd a h := by
  apply DSelection.bounds_decreasing <;> assumption

theorem interpolate_endpoints {a h b θ : ℝ} (ha : 0 < a) (hh : 0 < h) (hb : 0 < b)
    (hθ : 0 < θ) (hθ1 : θ < 1) :
    let U := (1 - θ) / (h + a)
    let V := θ / (b + h)
    0 < U ∧ 0 < V ∧ momentD a h b U V = (1 - θ) * leftEnd a h + θ * rightEnd h b := by
  apply DSelection.interpolate_endpoints <;> assumption

theorem moments_realized {U V : ℝ} (hU : 0 < U) (hV : 0 < V) :
    0 < V / (U + V) ∧ V / (U + V) < 1 ∧
      (U + V) * (1 - V / (U + V)) = U ∧ (U + V) * (V / (U + V)) = V := by
  apply DSelection.moments_realized <;> assumption

theorem moment_to_locus {a h b U V : ℝ} (ha : 0 < a) (hh : 0 < h) (hb : 0 < b)
    (hU : 0 < U) (hV : 0 < V) :
    momentD a h b U V = localD a h b (V / (U + V)) := by
  apply DSelection.moment_to_locus <;> assumption

theorem spectrum_independent_iff {a h b : ℝ} (ha : 0 < a) (hh : 0 < h) (hb : 0 < b) :
    (∀ U V : ℝ, 0 < U → 0 < V → momentD a h b U V = leftEnd a h) ↔ h^2 = a * b := by
  apply DSelection.spectrum_independent_iff <;> assumption

theorem constant_spectrum_iff {a h b : ℝ} (ha : 0 < a) (hh : 0 < h) (hb : 0 < b) :
    (∃ c : ℝ, ∀ U V : ℝ, 0 < U → 0 < V → momentD a h b U V = c) ↔ h^2 = a * b := by
  apply DSelection.constant_spectrum_iff <;> assumption

theorem inverse_odds_correction {a h b x z : ℝ} (hw : meanFitness a h b x ≠ 0) :
    ancestral a h x * abba a h b x z - derived h b x * baba a h b x z = 0 := by
  apply DSelection.inverse_odds_correction <;> assumption

theorem finite_correction {ι : Type*} (s : Finset ι) (a h b : ℝ) (x z w : ι → ℝ)
    (hw : ∀ i ∈ s, meanFitness a h b (x i) ≠ 0) :
    (∑ i ∈ s, w i * (ancestral a h (x i) * abba a h b (x i) (z i) -
      derived h b (x i) * baba a h b (x i) (z i))) = 0 := by
  apply DSelection.finite_correction <;> assumption

theorem multiplicative_selection {r x : ℝ} (hr : 0 < r) (hx : 0 < x) (hx1 : x < 1) :
    selected 1 r (r^2) x = oddsTilt r x := by
  apply DSelection.multiplicative_selection <;> assumption

theorem tilt_composition {r s x : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hx : 0 < x) (hx1 : x < 1) : oddsTilt r (oddsTilt s x) = oddsTilt (r * s) x := by
  apply DSelection.tilt_composition <;> assumption

theorem cumulative_selection_formula {rs : List ℝ} (hrs : ∀ r ∈ rs, 0 < r)
    {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    cumulativeSelection rs x = oddsTilt rs.prod x := by
  apply DSelection.cumulative_selection_formula <;> assumption

theorem tilt_pattern_ratio {r x z : ℝ} (hr : 0 < r) (hx : 0 < x) (hx1 : x < 1) :
    tiltAbba r x z = r * tiltBaba r x z := by
  apply DSelection.tilt_pattern_ratio <;> assumption

theorem dose_contrast {r A B : ℝ} (hr : 0 < r) (hB : 0 < B) (hA : A = r * B) :
    contrast A B = doseD r := by
  apply DSelection.dose_contrast <;> assumption

theorem finite_dose_ratio {ι : Type*} (s : Finset ι) (r : ℝ) (A B w : ι → ℝ)
    (hAB : ∀ i ∈ s, A i = r * B i) :
    (∑ i ∈ s, w i * A i) = r * (∑ i ∈ s, w i * B i) := by
  apply DSelection.finite_dose_ratio <;> assumption

theorem two_sided_ratio {r s x z : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hx : 0 < x) (hx1 : x < 1) :
    r * twoSidedAbba r s x z = s * twoSidedBaba r s x z := by
  apply DSelection.two_sided_ratio <;> assumption

theorem two_sided_contrast {r s A B : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hA : 0 < A) (hB : 0 < B) (hAB : r * A = s * B) :
    contrast A B = (s - r) / (s + r) := by
  apply DSelection.two_sided_contrast <;> assumption

theorem finite_two_sided_ratio {ι : Type*} (q : Finset ι) (r s : ℝ) (A B w : ι → ℝ)
    (hAB : ∀ i ∈ q, r * A i = s * B i) :
    r * (∑ i ∈ q, w i * A i) = s * (∑ i ∈ q, w i * B i) := by
  apply DSelection.finite_two_sided_ratio <;> assumption

theorem every_interior_contrast {d : ℝ} (hd0 : -1 < d) (hd1 : d < 1) :
    0 < (1 + d) / (1 - d) ∧ doseD ((1 + d) / (1 - d)) = d := by
  apply DSelection.every_interior_contrast <;> assumption

theorem informative_probability {r A B : ℝ} (hr : 0 < r) (hB : 0 < B) (hA : A = r * B) :
    A / (A + B) = r / (1 + r) := by
  apply DSelection.informative_probability <;> assumption

theorem word_mass_formula (p : ℝ) (xs : List Bool) :
    wordMass p xs = p ^ xs.count true * (1 - p) ^ xs.count false := by
  apply DSelection.word_mass_formula <;> assumption

theorem pair_pattern_difference {a b c d K x z : ℝ}
    (hw1 : meanFitness a 1 b x ≠ 0) (hw2 : meanFitness c 1 d x ≠ 0) :
    pairAbba a b c d x z - K * pairBaba a b c d x z =
      pairExposure a b c d x z * pairPolynomial a b c d K x := by
  apply DSelection.pair_pattern_difference <;> assumption

theorem two_sister_three_point_iff {a b c d K : ℝ} (hc : 0 < c) :
    (pairPolynomial a b c d K (1/4) = 0 ∧
      pairPolynomial a b c d K (1/2) = 0 ∧ pairPolynomial a b c d K (3/4) = 0) ↔
    ((K = 1 ∧ a = c ∧ b = d) ∨ (a*b = 1 ∧ c*d = 1 ∧ a = K*c)) := by
  apply DSelection.two_sister_three_point_iff <;> assumption

theorem two_sister_all_frequencies_iff {a b c d K : ℝ} (hc : 0 < c) :
    (∀ x : ℝ, pairPolynomial a b c d K x = 0) ↔
    ((K = 1 ∧ a = c ∧ b = d) ∨ (a*b = 1 ∧ c*d = 1 ∧ a = K*c)) := by
  apply DSelection.two_sister_all_frequencies_iff <;> assumption

theorem two_sister_interior_iff {a b c d K : ℝ} (hc : 0 < c) :
    (∀ x : ℝ, 0 < x → x < 1 → pairPolynomial a b c d K x = 0) ↔
    ((K = 1 ∧ a = c ∧ b = d) ∨ (a*b = 1 ∧ c*d = 1 ∧ a = K*c)) := by
  apply DSelection.two_sister_interior_iff <;> assumption

theorem pair_pattern_ratio_iff {a b c d K x z : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hx : 0 < x) (hx1 : x < 1) (hz : 0 < z) :
    (pairAbba a b c d x z = K * pairBaba a b c d x z) ↔
      pairPolynomial a b c d K x = 0 := by
  apply DSelection.pair_pattern_ratio_iff <;> assumption

theorem two_sister_universal_iff {a b c d K : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    (∀ x : ℝ, 0 < x → x < 1 → pairAbba a b c d x 1 = K * pairBaba a b c d x 1) ↔
    ((K = 1 ∧ a = c ∧ b = d) ∨ (a*b = 1 ∧ c*d = 1 ∧ a = K*c)) := by
  apply DSelection.two_sister_universal_iff <;> assumption

theorem selection_trial_valid {a h b x z : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hb : 0 < b) (hx : 0 < x) (hx1 : x < 1) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    validTrial (abba a h b x z, baba a h b x z) := by
  apply DSelection.selection_trial_valid <;> assumption

theorem count_table_exact (ps : List Trial) (f : PatternCounts → ℝ) :
    (countPMF ps).sum (fun c p => p * f c) = countEval ps f := by
  apply DSelection.count_table_exact <;> assumption

theorem count_experiment_normalized (ps : List Trial) (r : ℝ) :
    countEval ps (fun _ => r) = r := by
  apply DSelection.count_experiment_normalized <;> assumption

theorem count_experiment_nonnegative (ps : List Trial)
    (hp : ∀ p ∈ ps, validTrial p) (f : PatternCounts → ℝ) (hf : ∀ c, 0 ≤ f c) :
    0 ≤ countEval ps f := by
  apply DSelection.count_experiment_nonnegative <;> assumption

theorem count_total_bernoulli (ps : List Trial) (f : ℕ → ℝ) :
    countEval ps (fun c => f (c.1 + c.2)) = bernEval (ps.map trialInfo) f := by
  apply DSelection.count_total_bernoulli <;> assumption

theorem all_uninformative_probability (ps : List Trial) :
    countEval ps (fun c => if c.1 + c.2 = 0 then 1 else 0) = noData ps := by
  apply DSelection.all_uninformative_probability <;> assumption

theorem nonempty_conditioning_positive (ps : List Trial)
    (hp : ∀ p ∈ ps, validTrial p) (hi : ∃ p ∈ ps, 0 < trialInfo p) :
    0 < 1 - noData ps := by
  apply DSelection.nonempty_conditioning_positive <;> assumption

theorem conditional_tail_table (ps : List Trial) (d : ℝ) :
    conditionalTail ps d =
      (countPMF ps).sum (fun c p => p *
        (if c.1 + c.2 = 0 then 0 else if d ≤ ratioPayoff c then 1 else 0)) /
      (1 - noData ps) := by
  apply DSelection.conditional_tail_table <;> assumption

theorem count_generating_function (ps : List Trial) (u v : ℝ) :
    countEval ps (fun c => u ^ c.1 * v ^ c.2) =
      (ps.map (fun p => trialNull p + p.1 * u + p.2 * v)).prod := by
  apply DSelection.count_generating_function <;> assumption

theorem finite_score_identity (ps : List Trial) (r s : ℝ) (f : ℕ → ℝ) :
    countEval ps (fun c => (r * (c.1 : ℝ) + s * (c.2 : ℝ)) * f (c.1 + c.2)) =
      influenceSum ps r s f := by
  apply DSelection.finite_score_identity <;> assumption

theorem signed_count_step (p : Trial) (ps : List Trial) (f : ℕ → ℝ) :
    countEval (p :: ps) (fun c => ((c.1 : ℝ) - (c.2 : ℝ)) * f (c.1 + c.2)) =
      trialNull p * countEval ps
        (fun c => ((c.1 : ℝ) - (c.2 : ℝ)) * f (c.1 + c.2)) +
      trialInfo p * countEval ps
        (fun c => ((c.1 : ℝ) - (c.2 : ℝ)) * f (c.1 + c.2 + 1)) +
      trialDelta p * bernEval (ps.map trialInfo) (fun m => f (m + 1)) := by
  apply DSelection.signed_count_step <;> assumption

theorem sampled_mean_formula (ps : List Trial) :
    sampledMean ps =
      ((leaveOne ps).map (fun q => trialDelta q.1 *
        reciprocalCount (q.2.map trialInfo) 1)).sum / (1 - noData ps) := by
  apply DSelection.sampled_mean_formula <;> assumption

theorem informative_weight_sum (ps : List Trial) :
    ((leaveOne ps).map (fun q => trialInfo q.1 *
      reciprocalCount (q.2.map trialInfo) 1)).sum = 1 - noData ps := by
  apply DSelection.informative_weight_sum <;> assumption

theorem reciprocal_weights_positive (ps : List ℝ)
    (hp : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) :
    0 < reciprocalCount ps 1 ∧ 0 < reciprocalGap ps := by
  apply DSelection.reciprocal_weights_positive <;> assumption

theorem leave_one_out_difference (p q : ℝ) (ps : List ℝ) :
    reciprocalCount (q :: ps) 1 - reciprocalCount (p :: ps) 1 =
      (p - q) * reciprocalGap ps := by
  apply DSelection.leave_one_out_difference <;> assumption

theorem bernoulli_order_invariant (ps qs : List ℝ) (h : ps.Perm qs) (f : ℕ → ℝ) :
    bernEval ps f = bernEval qs f := by
  apply DSelection.bernoulli_order_invariant <;> assumption

theorem pairwise_bias_identity {ι : Type} [Fintype ι] (t d e : ι → ℝ)
    (hT : (∑ i, t i) ≠ 0) (hZ : (∑ i, t i * e i) ≠ 0) :
    (∑ i, t i * d i * e i) / (∑ i, t i * e i) -
      (∑ i, t i * d i) / (∑ i, t i) =
    (∑ i, ∑ j, t i * t j * (d i - d j) * (e i - e j)) /
      (2 * (∑ i, t i) * (∑ i, t i * e i)) := by
  apply DSelection.pairwise_bias_identity <;> assumption

theorem concordant_bias_nonnegative {ι : Type} [Fintype ι] (t d e : ι → ℝ)
    (ht : ∀ i, 0 ≤ t i) (hT : 0 < ∑ i, t i) (hZ : 0 < ∑ i, t i * e i)
    (horder : ∀ i j, 0 ≤ (d i - d j) * (e i - e j)) :
    (∑ i, t i * d i) / (∑ i, t i) ≤
      (∑ i, t i * d i * e i) / (∑ i, t i * e i) := by
  apply DSelection.concordant_bias_nonnegative <;> assumption

theorem local_contrast_difference {a h b x y : ℝ}
    (hx : derived h b x + ancestral a h x ≠ 0)
    (hy : derived h b y + ancestral a h y ≠ 0) :
    localD a h b x - localD a h b y =
      2 * (a * b - h^2) * (x - y) /
        ((derived h b x + ancestral a h x) * (derived h b y + ancestral a h y)) := by
  apply DSelection.local_contrast_difference <;> assumption

theorem common_contrast_sample_mean (ps : List Trial) (d : ℝ)
    (hd : ∀ p ∈ ps, trialDelta p = d * trialInfo p) (hZ : 1 - noData ps ≠ 0) :
    sampledMean ps = d := by
  apply DSelection.common_contrast_sample_mean <;> assumption

theorem two_locus_sample_mean (A B C D : ℝ) :
    sampledMean [(A, B), (C, D)] =
      ((A - B) * (1 - (C + D) / 2) + (C - D) * (1 - (A + B) / 2)) /
        ((A + B) + (C + D) - (A + B) * (C + D)) := by
  apply DSelection.two_locus_sample_mean <;> assumption

theorem biological_two_locus_formulas {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    expectedCountContrast (overdominantPair (7/10) z) = 13/4695 ∧
    1 - noData (overdominantPair (7/10) z) = z * (11268 - 1701 * z) / 16756 ∧
    sampledMean (overdominantPair (7/10) z) = (52 - 189 * z) / (18780 - 2835 * z) := by
  apply DSelection.biological_two_locus_formulas <;> assumption

theorem biological_sign_reversal_iff {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    0 < expectedCountContrast (overdominantPair (7/10) z) ∧
    (sampledMean (overdominantPair (7/10) z) < 0 ↔ 52/189 < z) := by
  apply DSelection.biological_sign_reversal_iff <;> assumption

theorem interior_biological_sign_reversal :
    expectedCountContrast (overdominantPair (7/10) (9/10)) = 13/4695 ∧
    sampledMean (overdominantPair (7/10) (9/10)) = -1181/162285 ∧
    1 - noData (overdominantPair (7/10) (9/10)) = 876339/1675600 := by
  apply DSelection.interior_biological_sign_reversal <;> assumption

end DSelectionChallenge
