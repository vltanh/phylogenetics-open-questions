import DSelection.Defs

open scoped BigOperators
namespace DSelection

lemma ancestral_pos {a h x : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hx : 0 < x) (hx1 : x < 1) : 0 < ancestral a h x := by
  unfold ancestral
  positivity

lemma derived_pos {h b x : ℝ} (hh : 0 < h) (hb : 0 < b)
    (hx : 0 < x) (hx1 : x < 1) : 0 < derived h b x := by
  unfold derived
  positivity

lemma meanFitness_eq (a h b x : ℝ) :
    meanFitness a h b x = (1 - x) * ancestral a h x + x * derived h b x := by
  unfold meanFitness ancestral derived
  ring

lemma meanFitness_pos {a h b x : ℝ} (ha : 0 < a) (hh : 0 < h) (hb : 0 < b)
    (hx : 0 < x) (hx1 : x < 1) : 0 < meanFitness a h b x := by
  rw [meanFitness_eq]
  have hu := ancestral_pos ha hh hx hx1
  have hv := derived_pos hh hb hx hx1
  positivity

/-- Lemma 1: actual diploid-selection pattern probabilities factor through two marginal fitnesses. -/
theorem pattern_factorization {a h b x z : ℝ} (hw : meanFitness a h b x ≠ 0) :
    abba a h b x z = exposure a h b x z * derived h b x ∧
    baba a h b x z = exposure a h b x z * ancestral a h x := by
  unfold abba baba selected exposure derived ancestral
  constructor
  · field_simp
    <;> ring
  · field_simp [hw]
    unfold meanFitness
    ring

theorem local_contrast {a h b x z : ℝ} (ha : 0 < a) (hh : 0 < h) (hb : 0 < b)
    (hx : 0 < x) (hx1 : x < 1) (hz : 0 < z) :
    contrast (abba a h b x z) (baba a h b x z) = localD a h b x := by
  have hw := meanFitness_pos ha hh hb hx hx1
  have ht : 0 < exposure a h b x z := by unfold exposure; positivity
  have hu := ancestral_pos ha hh hx hx1
  have hv := derived_pos hh hb hx hx1
  obtain ⟨hA, hB⟩ := pattern_factorization (ne_of_gt hw)
  rw [hA, hB]
  unfold contrast localD
  field_simp
  <;> ring

/-- Theorem 2: every finite ancestral-frequency spectrum reduces to two explicit moments. -/
theorem finite_spectrum_reduction {ι : Type*} (s : Finset ι) (a h b : ℝ)
    (x t : ι → ℝ) :
    contrast (∑ i ∈ s, t i * derived h b (x i))
      (∑ i ∈ s, t i * ancestral a h (x i)) =
    momentD a h b (∑ i ∈ s, t i * (1 - x i)) (∑ i ∈ s, t i * x i) := by
  have hA : (∑ i ∈ s, t i * derived h b (x i)) =
      h * (∑ i ∈ s, t i * (1 - x i)) + b * (∑ i ∈ s, t i * x i) := by
    simp only [derived, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hB : (∑ i ∈ s, t i * ancestral a h (x i)) =
      a * (∑ i ∈ s, t i * (1 - x i)) + h * (∑ i ∈ s, t i * x i) := by
    simp only [ancestral, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hA, hB]
  unfold contrast momentD
  congr 1 <;> ring

theorem physical_spectrum_reduction {ι : Type*} (s : Finset ι) (a h b : ℝ)
    (x z w : ι → ℝ) (hw : ∀ i ∈ s, meanFitness a h b (x i) ≠ 0) :
    contrast (∑ i ∈ s, w i * abba a h b (x i) (z i))
      (∑ i ∈ s, w i * baba a h b (x i) (z i)) =
    momentD a h b
      (∑ i ∈ s, (w i * exposure a h b (x i) (z i)) * (1 - x i))
      (∑ i ∈ s, (w i * exposure a h b (x i) (z i)) * x i) := by
  have hA : (∑ i ∈ s, w i * abba a h b (x i) (z i)) =
      ∑ i ∈ s, (w i * exposure a h b (x i) (z i)) * derived h b (x i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [(pattern_factorization (hw i hi)).1]
    ring
  have hB : (∑ i ∈ s, w i * baba a h b (x i) (z i)) =
      ∑ i ∈ s, (w i * exposure a h b (x i) (z i)) * ancestral a h (x i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [(pattern_factorization (hw i hi)).2]
    ring
  rw [hA, hB]
  exact finite_spectrum_reduction s a h b x (fun i => w i * exposure a h b (x i) (z i))

theorem spectrum_moments_pos {ι : Type*} (s : Finset ι) (x t : ι → ℝ)
    (hx : ∀ i ∈ s, 0 < x i ∧ x i < 1) (ht : ∀ i ∈ s, 0 ≤ t i)
    (he : ∃ i ∈ s, 0 < t i) :
    0 < (∑ i ∈ s, t i * (1 - x i)) ∧ 0 < (∑ i ∈ s, t i * x i) := by
  obtain ⟨j, hj, htj⟩ := he
  constructor
  · apply Finset.sum_pos'
    · intro i hi
      exact mul_nonneg (ht i hi) (le_of_lt (sub_pos.mpr (hx i hi).2))
    · exact ⟨j, hj, mul_pos htj (sub_pos.mpr (hx j hj).2)⟩
  · apply Finset.sum_pos'
    · intro i hi
      exact mul_nonneg (ht i hi) (le_of_lt (hx i hi).1)
    · exact ⟨j, hj, mul_pos htj (hx j hj).1⟩

lemma moment_den_pos {a h b U V : ℝ} (ha : 0 < a) (hh : 0 < h) (hb : 0 < b)
    (hU : 0 < U) (hV : 0 < V) : 0 < (h + a) * U + (b + h) * V := by positivity

/-- Theorem 3(a): exact endpoint-gap formulas, including the determinant controlling dominance. -/
theorem endpoint_gaps {a h b U V : ℝ} (ha : 0 < a) (hh : 0 < h) (hb : 0 < b)
    (hU : 0 < U) (hV : 0 < V) :
    momentD a h b U V - leftEnd a h =
      2 * (a * b - h^2) * V / (((h + a) * U + (b + h) * V) * (h + a)) ∧
    rightEnd h b - momentD a h b U V =
      2 * (a * b - h^2) * U / ((b + h) * ((h + a) * U + (b + h) * V)) := by
  have hd := moment_den_pos ha hh hb hU hV
  have h0 : h + a ≠ 0 := ne_of_gt (by positivity : 0 < h + a)
  have h1 : b + h ≠ 0 := ne_of_gt (by positivity : 0 < b + h)
  unfold momentD leftEnd rightEnd
  constructor <;> field_simp <;> ring

/-- Theorem 3(b): sharp strict bounds when ab > h². -/
theorem bounds_increasing {a h b U V : ℝ} (ha : 0 < a) (hh : 0 < h) (hb : 0 < b)
    (hU : 0 < U) (hV : 0 < V) (hdet : h^2 < a * b) :
    leftEnd a h < momentD a h b U V ∧ momentD a h b U V < rightEnd h b := by
  obtain ⟨hL, hR⟩ := endpoint_gaps ha hh hb hU hV
  have hd := moment_den_pos ha hh hb hU hV
  have h0 : 0 < h + a := by positivity
  have h1 : 0 < b + h := by positivity
  have h2 : 0 < a * b - h^2 := sub_pos.mpr hdet
  have hLpos : 0 < momentD a h b U V - leftEnd a h := by rw [hL]; positivity
  have hRpos : 0 < rightEnd h b - momentD a h b U V := by rw [hR]; positivity
  exact ⟨sub_pos.mp hLpos, sub_pos.mp hRpos⟩

/-- Theorem 3(c): sharp strict bounds when ab < h². -/
theorem bounds_decreasing {a h b U V : ℝ} (ha : 0 < a) (hh : 0 < h) (hb : 0 < b)
    (hU : 0 < U) (hV : 0 < V) (hdet : a * b < h^2) :
    rightEnd h b < momentD a h b U V ∧ momentD a h b U V < leftEnd a h := by
  obtain ⟨hL, hR⟩ := endpoint_gaps ha hh hb hU hV
  have hd := moment_den_pos ha hh hb hU hV
  have h0 : 0 < h + a := by positivity
  have h1 : 0 < b + h := by positivity
  have h2 : a * b - h^2 < 0 := sub_neg.mpr hdet
  have hLneg : momentD a h b U V - leftEnd a h < 0 := by
    rw [hL]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by norm_num) h2) hV) (mul_pos hd h0)
  have hRneg : rightEnd h b - momentD a h b U V < 0 := by
    rw [hR]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by norm_num) h2) hU) (mul_pos h1 hd)
  constructor <;> linarith

/-- Theorem 3(d): every convex combination of the two endpoints is attained by positive moments. -/
theorem interpolate_endpoints {a h b θ : ℝ} (ha : 0 < a) (hh : 0 < h) (hb : 0 < b)
    (hθ : 0 < θ) (hθ1 : θ < 1) :
    let U := (1 - θ) / (h + a)
    let V := θ / (b + h)
    0 < U ∧ 0 < V ∧ momentD a h b U V = (1 - θ) * leftEnd a h + θ * rightEnd h b := by
  dsimp
  have h0 : h + a ≠ 0 := ne_of_gt (by positivity : 0 < h + a)
  have h1 : b + h ≠ 0 := ne_of_gt (by positivity : 0 < b + h)
  refine ⟨by positivity, by positivity, ?_⟩
  have hd : (h + a) * ((1 - θ) / (h + a)) + (b + h) * (θ / (b + h)) = 1 := by
    field_simp
    <;> ring
  unfold momentD leftEnd rightEnd
  rw [hd, div_one]
  ring

/-- Any positive moment pair corresponds, up to scale, to a single polymorphic frequency. -/
theorem moments_realized {U V : ℝ} (hU : 0 < U) (hV : 0 < V) :
    0 < V / (U + V) ∧ V / (U + V) < 1 ∧
      (U + V) * (1 - V / (U + V)) = U ∧ (U + V) * (V / (U + V)) = V := by
  have hs : 0 < U + V := add_pos hU hV
  refine ⟨div_pos hV hs, (div_lt_one hs).mpr (by linarith), ?_, ?_⟩
  · field_simp [ne_of_gt hs]
    <;> ring
  · field_simp [ne_of_gt hs]

theorem moment_to_locus {a h b U V : ℝ} (ha : 0 < a) (hh : 0 < h) (hb : 0 < b)
    (hU : 0 < U) (hV : 0 < V) :
    momentD a h b U V = localD a h b (V / (U + V)) := by
  have hp := moments_realized hU hV
  have hs : 0 < U + V := add_pos hU hV
  have hd := moment_den_pos ha hh hb hU hV
  have hld : 0 < derived h b (V / (U + V)) + ancestral a h (V / (U + V)) :=
    add_pos (derived_pos hh hb hp.1 hp.2.1) (ancestral_pos ha hh hp.1 hp.2.1)
  unfold momentD localD
  rw [div_eq_div_iff hd.ne' hld.ne']
  unfold ancestral derived
  field_simp
  ring

/-- Theorem 4(a): all spectra have the same contrast exactly at multiplicative fitness. -/
theorem spectrum_independent_iff {a h b : ℝ} (ha : 0 < a) (hh : 0 < h) (hb : 0 < b) :
    (∀ U V : ℝ, 0 < U → 0 < V → momentD a h b U V = leftEnd a h) ↔ h^2 = a * b := by
  constructor
  · intro hall
    have he := (endpoint_gaps ha hh hb (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 1)).1
    rw [hall 1 1 (by norm_num) (by norm_num), sub_self] at he
    have hd : ((h + a) * 1 + (b + h) * 1) * (h + a) ≠ 0 := by positivity
    have hn : 2 * (a * b - h^2) * 1 = 0 :=
      (div_eq_zero_iff.mp he.symm).resolve_right hd
    nlinarith
  · intro he U V hU hV
    have hg := (endpoint_gaps ha hh hb hU hV).1
    rw [he, sub_self, mul_zero, zero_mul, zero_div] at hg
    linarith

theorem constant_spectrum_iff {a h b : ℝ} (ha : 0 < a) (hh : 0 < h) (hb : 0 < b) :
    (∃ c : ℝ, ∀ U V : ℝ, 0 < U → 0 < V → momentD a h b U V = c) ↔ h^2 = a * b := by
  constructor
  · rintro ⟨c, hc⟩
    have he : momentD a h b 1 1 = momentD a h b 1 2 :=
      (hc 1 1 (by norm_num) (by norm_num)).trans (hc 1 2 (by norm_num) (by norm_num)).symm
    have hd1 : (h + a) * 1 + (b + h) * 1 ≠ 0 := by positivity
    have hd2 : (h + a) * 1 + (b + h) * 2 ≠ 0 := by positivity
    unfold momentD at he
    have hcros := (div_eq_div_iff hd1 hd2).mp he
    nlinarith
  · intro he
    exact ⟨leftEnd a h, (spectrum_independent_iff ha hh hb).mpr he⟩

/-- Theorem 4(b): locuswise correction removes arbitrary dominance without knowing z. -/
theorem inverse_odds_correction {a h b x z : ℝ} (hw : meanFitness a h b x ≠ 0) :
    ancestral a h x * abba a h b x z - derived h b x * baba a h b x z = 0 := by
  obtain ⟨hA, hB⟩ := pattern_factorization hw
  rw [hA, hB]
  ring

theorem finite_correction {ι : Type*} (s : Finset ι) (a h b : ℝ) (x z w : ι → ℝ)
    (hw : ∀ i ∈ s, meanFitness a h b (x i) ≠ 0) :
    (∑ i ∈ s, w i * (ancestral a h (x i) * abba a h b (x i) (z i) -
      derived h b (x i) * baba a h b (x i) (z i))) = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  rw [inverse_odds_correction (hw i hi), mul_zero]

lemma tilt_den_pos {r x : ℝ} (hr : 0 < r) (hx : 0 < x) (hx1 : x < 1) :
    0 < 1 - x + r * x := by positivity

lemma tilt_interior {r x : ℝ} (hr : 0 < r) (hx : 0 < x) (hx1 : x < 1) :
    0 < oddsTilt r x ∧ oddsTilt r x < 1 := by
  have hd := tilt_den_pos hr hx hx1
  unfold oddsTilt
  exact ⟨div_pos (mul_pos hr hx) hd, (div_lt_one hd).mpr (by linarith)⟩

/-- Theorem 5(a): the standard multiplicative diploid model is an odds multiplier. -/
theorem multiplicative_selection {r x : ℝ} (hr : 0 < r) (hx : 0 < x) (hx1 : x < 1) :
    selected 1 r (r^2) x = oddsTilt r x := by
  have hw := meanFitness_pos (by norm_num : (0 : ℝ) < 1) hr (sq_pos_of_pos hr) hx hx1
  have hd := tilt_den_pos hr hx hx1
  unfold selected oddsTilt
  field_simp
  unfold meanFitness
  ring

/-- Theorem 5(b): arbitrary positive generations compose by multiplying their odds factors. -/
theorem tilt_composition {r s x : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hx : 0 < x) (hx1 : x < 1) : oddsTilt r (oddsTilt s x) = oddsTilt (r * s) x := by
  have hd := tilt_den_pos hs hx hx1
  have hinner := tilt_interior hs hx hx1
  have hd2 := tilt_den_pos hr hinner.1 hinner.2
  have hd3 := tilt_den_pos (mul_pos hr hs) hx hx1
  unfold oddsTilt at *
  rw [div_eq_div_iff hd2.ne' hd3.ne']
  field_simp
  ring

lemma prod_pos_of_list {rs : List ℝ} (hrs : ∀ r ∈ rs, 0 < r) : 0 < rs.prod := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
      simp only [List.prod_cons]
      exact mul_pos (hrs r (by simp)) (ih (by intro s hs; exact hrs s (by simp [hs])))

theorem cumulative_selection_formula {rs : List ℝ} (hrs : ∀ r ∈ rs, 0 < r)
    {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    cumulativeSelection rs x = oddsTilt rs.prod x := by
  induction rs with
  | nil => simp [cumulativeSelection, oddsTilt]
  | cons r rs ih =>
      have hr : 0 < r := hrs r (by simp)
      have htail : ∀ s ∈ rs, 0 < s := by intro s hs; exact hrs s (by simp [hs])
      simp only [cumulativeSelection, List.prod_cons]
      rw [ih htail]
      exact tilt_composition hr (prod_pos_of_list htail) hx hx1

/-- Theorem 5(c): exact dose calibration, independent of the ancestral spectrum. -/
theorem tilt_pattern_ratio {r x z : ℝ} (hr : 0 < r) (hx : 0 < x) (hx1 : x < 1) :
    tiltAbba r x z = r * tiltBaba r x z := by
  have hd := tilt_den_pos hr hx hx1
  unfold tiltAbba tiltBaba oddsTilt
  field_simp
  <;> ring

theorem dose_contrast {r A B : ℝ} (hr : 0 < r) (hB : 0 < B) (hA : A = r * B) :
    contrast A B = doseD r := by
  have hs : 0 < r * B + B := by positivity
  rw [hA]
  unfold contrast doseD
  field_simp
  <;> ring

theorem finite_dose_ratio {ι : Type*} (s : Finset ι) (r : ℝ) (A B w : ι → ℝ)
    (hAB : ∀ i ∈ s, A i = r * B i) :
    (∑ i ∈ s, w i * A i) = r * (∑ i ∈ s, w i * B i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hAB i hi]
  ring

theorem two_sided_ratio {r s x z : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hx : 0 < x) (hx1 : x < 1) :
    r * twoSidedAbba r s x z = s * twoSidedBaba r s x z := by
  have hd1 := tilt_den_pos hr hx hx1
  have hd2 := tilt_den_pos hs hx hx1
  unfold twoSidedAbba twoSidedBaba oddsTilt
  field_simp [ne_of_gt hd1, ne_of_gt hd2]
  <;> ring

theorem two_sided_contrast {r s A B : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hA : 0 < A) (hB : 0 < B) (hAB : r * A = s * B) :
    contrast A B = (s - r) / (s + r) := by
  have htot : A + B ≠ 0 := ne_of_gt (add_pos hA hB)
  have hfit : s + r ≠ 0 := ne_of_gt (add_pos hs hr)
  unfold contrast
  apply (div_eq_div_iff htot hfit).mpr
  nlinarith

theorem finite_two_sided_ratio {ι : Type*} (q : Finset ι) (r s : ℝ) (A B w : ι → ℝ)
    (hAB : ∀ i ∈ q, r * A i = s * B i) :
    r * (∑ i ∈ q, w i * A i) = s * (∑ i ∈ q, w i * B i) := by
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  calc
    r * (w i * A i) = w i * (r * A i) := by ring
    _ = w i * (s * B i) := by rw [hAB i hi]
    _ = s * (w i * B i) := by ring

/-- Theorem 6: every interior D value is produced by positive multiplicative selection, without migration. -/
theorem every_interior_contrast {d : ℝ} (hd0 : -1 < d) (hd1 : d < 1) :
    0 < (1 + d) / (1 - d) ∧ doseD ((1 + d) / (1 - d)) = d := by
  have hm : 0 < 1 - d := by linarith
  have hp : 0 < 1 + d := by linarith
  refine ⟨div_pos hp hm, ?_⟩
  have hr : 0 < (1 + d) / (1 - d) + 1 := by positivity
  unfold doseD
  field_simp
  <;> ring

/-- Theorem 7(a): conditioning on an informative locus yields the exact common odds. -/
theorem informative_probability {r A B : ℝ} (hr : 0 < r) (hB : 0 < B) (hA : A = r * B) :
    A / (A + B) = r / (1 + r) := by
  have hs : 0 < r * B + B := by positivity
  rw [hA]
  field_simp
  <;> ring

/-- Theorem 7(b): exact ordered finite-locus likelihood; no asymptotic argument is used. -/
theorem word_mass_formula (p : ℝ) (xs : List Bool) :
    wordMass p xs = p ^ xs.count true * (1 - p) ^ xs.count false := by
  induction xs with
  | nil => simp [wordMass]
  | cons x xs ih =>
      cases x <;> simp [wordMass, ih, pow_succ] <;> ring

/-- Theorem 8(a): the full two-sister model reduces to an explicit quadratic. -/
theorem pair_pattern_difference {a b c d K x z : ℝ}
    (hw1 : meanFitness a 1 b x ≠ 0) (hw2 : meanFitness c 1 d x ≠ 0) :
    pairAbba a b c d x z - K * pairBaba a b c d x z =
      pairExposure a b c d x z * pairPolynomial a b c d K x := by
  unfold pairAbba pairBaba selected pairExposure pairPolynomial
  field_simp [hw1, hw2]
  unfold meanFitness
  ring

lemma pair_endpoints (a b c d K : ℝ) :
    pairPolynomial a b c d K 0 =
      3 * pairPolynomial a b c d K (1/4) - 3 * pairPolynomial a b c d K (1/2) +
        pairPolynomial a b c d K (3/4) ∧
    pairPolynomial a b c d K 1 =
      pairPolynomial a b c d K (1/4) - 3 * pairPolynomial a b c d K (1/2) +
        3 * pairPolynomial a b c d K (3/4) := by
  unfold pairPolynomial
  constructor <;> ring

lemma pair_coefficients (a b c d K x : ℝ) :
    pairPolynomial a b c d K x =
      (a - K*c)*(1-x)^2 + (1+a*d-K-K*b*c)*x*(1-x) + (d-K*b)*x^2 := by
  unfold pairPolynomial
  ring

/-- Theorem 8(b): three interior frequencies certify all frequencies.
Equal normalized fitnesses and multiplicative fitnesses are the only possibilities. -/
theorem two_sister_three_point_iff {a b c d K : ℝ} (hc : 0 < c) :
    (pairPolynomial a b c d K (1/4) = 0 ∧
      pairPolynomial a b c d K (1/2) = 0 ∧ pairPolynomial a b c d K (3/4) = 0) ↔
    ((K = 1 ∧ a = c ∧ b = d) ∨ (a*b = 1 ∧ c*d = 1 ∧ a = K*c)) := by
  constructor
  · rintro ⟨hp, hm, hq⟩
    obtain ⟨he0, he1⟩ := pair_endpoints a b c d K
    rw [hp, hm, hq] at he0 he1
    have ha : a = K*c := by
      have hz : a - K*c = 0 := by simpa [pairPolynomial] using he0
      linarith
    have hd : d = K*b := by
      have hz : d - K*b = 0 := by simpa [pairPolynomial] using he1
      linarith
    have hmid : (1+d)*(a+1) = K*(1+b)*(c+1) := by
      unfold pairPolynomial at hm
      nlinarith
    rw [ha, hd] at hmid
    have hf : (K-1)*(K*c*b-1) = 0 := by nlinarith [hmid]
    rcases mul_eq_zero.mp hf with hk | hp'
    · have hk1 : K = 1 := by linarith
      left
      refine ⟨hk1, ?_, ?_⟩
      · simpa [hk1] using ha
      · simpa [hk1] using hd.symm
    · right
      refine ⟨?_, ?_, ha⟩
      · rw [ha]
        nlinarith [hp']
      · rw [hd]
        nlinarith [hp']
  · intro h
    have hall : ∀ x : ℝ, pairPolynomial a b c d K x = 0 := by
      rcases h with ⟨hk, ha, hb⟩ | ⟨hab, hcd, ha⟩
      · intro x
        rw [hk, ha, hb]
        unfold pairPolynomial
        ring
      · have hkbc : K*b*c = 1 := by
          calc
            K*b*c = a*b := by rw [ha]; ring
            _ = 1 := hab
        have hd : d = K*b := by
          apply mul_left_cancel₀ (ne_of_gt hc)
          calc
            c*d = 1 := hcd
            _ = c*(K*b) := by nlinarith [hkbc]
        have had : a*d = K := by
          calc
            a*d = K*(c*d) := by rw [ha]; ring
            _ = K := by rw [hcd, mul_one]
        intro x
        rw [pair_coefficients, ha, hd]
        have hmid : 1+(K*c)*(K*b)-K-K*b*c = 0 := by
          have hh : (K*c)*(K*b) = K := by rw [← ha, ← hd, had]
          rw [hh, hkbc]
          ring
        rw [sub_self, sub_self, hmid]
        ring
    exact ⟨hall (1/4), hall (1/2), hall (3/4)⟩

theorem two_sister_all_frequencies_iff {a b c d K : ℝ} (hc : 0 < c) :
    (∀ x : ℝ, pairPolynomial a b c d K x = 0) ↔
    ((K = 1 ∧ a = c ∧ b = d) ∨ (a*b = 1 ∧ c*d = 1 ∧ a = K*c)) := by
  constructor
  · intro hall
    exact (two_sister_three_point_iff hc).mp ⟨hall (1/4), hall (1/2), hall (3/4)⟩
  · intro h
    have hpts := (two_sister_three_point_iff hc).mpr h
    obtain ⟨hp, hm, hq⟩ := hpts
    intro x
    have he : pairPolynomial a b c d K x =
        (8*x^2-10*x+3)*pairPolynomial a b c d K (1/4) +
        (-16*x^2+16*x-3)*pairPolynomial a b c d K (1/2) +
        (8*x^2-6*x+1)*pairPolynomial a b c d K (3/4) := by
      unfold pairPolynomial
      ring
    rw [he, hp, hm, hq]
    ring

theorem two_sister_interior_iff {a b c d K : ℝ} (hc : 0 < c) :
    (∀ x : ℝ, 0 < x → x < 1 → pairPolynomial a b c d K x = 0) ↔
    ((K = 1 ∧ a = c ∧ b = d) ∨ (a*b = 1 ∧ c*d = 1 ∧ a = K*c)) := by
  constructor
  · intro h
    apply (two_sister_three_point_iff hc).mp
    exact ⟨h (1/4) (by norm_num) (by norm_num),
      h (1/2) (by norm_num) (by norm_num), h (3/4) (by norm_num) (by norm_num)⟩
  · intro h x _ _
    exact (two_sister_all_frequencies_iff hc).mpr h x

theorem pair_pattern_ratio_iff {a b c d K x z : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hx : 0 < x) (hx1 : x < 1) (hz : 0 < z) :
    (pairAbba a b c d x z = K * pairBaba a b c d x z) ↔
      pairPolynomial a b c d K x = 0 := by
  have hw1 := meanFitness_pos ha (by norm_num : (0 : ℝ) < 1) hb hx hx1
  have hw2 := meanFitness_pos hc (by norm_num : (0 : ℝ) < 1) hd hx hx1
  have ht : 0 < pairExposure a b c d x z := by unfold pairExposure; positivity
  have he := pair_pattern_difference (K := K) (z := z) (ne_of_gt hw1) (ne_of_gt hw2)
  constructor
  · intro h
    have hm : pairExposure a b c d x z * pairPolynomial a b c d K x = 0 := by
      rw [← he, h, sub_self]
    exact (mul_eq_zero.mp hm).resolve_left (ne_of_gt ht)
  · intro h
    rw [h, mul_zero] at he
    exact sub_eq_zero.mp he

/-- Exact universal two-sister classification in the biological (strictly polymorphic) domain. -/
theorem two_sister_universal_iff {a b c d K : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    (∀ x : ℝ, 0 < x → x < 1 → pairAbba a b c d x 1 = K * pairBaba a b c d x 1) ↔
    ((K = 1 ∧ a = c ∧ b = d) ∨ (a*b = 1 ∧ c*d = 1 ∧ a = K*c)) := by
  constructor
  · intro h
    apply (two_sister_interior_iff hc).mp
    intro x hx hx1
    exact (pair_pattern_ratio_iff ha hb hc hd hx hx1 (by norm_num : (0 : ℝ) < 1)).mp (h x hx hx1)
  · intro h x hx hx1
    apply (pair_pattern_ratio_iff ha hb hc hd hx hx1 (by norm_num : (0 : ℝ) < 1)).mpr
    exact (two_sister_interior_iff hc).mpr h x hx hx1

end DSelection
