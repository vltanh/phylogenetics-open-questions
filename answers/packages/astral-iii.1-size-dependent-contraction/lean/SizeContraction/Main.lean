import SizeContraction.Defs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SizeContraction

theorem quartet_count : quartetMasks.card = 15 := by decide

theorem score_le_fifteen (S G : SplitTree) : score S G ≤ 15 := by
  calc
    score S G ≤ quartetMasks.card := Finset.card_filter_le _ _
    _ = 15 := quartet_count

theorem arbitrary_score_gap_lower (S R G : SplitTree) :
    (-15 : ℝ) ≤ (score R G : ℝ) - score S G := by
  have hS : (score S G : ℝ) ≤ 15 := by exact_mod_cast score_le_fifteen S G
  have hR : (0 : ℝ) ≤ score R G := Nat.cast_nonneg _
  linarith

/-- The full quartet objective, on all 15 four-sets, is used here. -/
theorem literal_gap_table : ∀ (g : Fin 3) (mask : Fin 8),
    gap g mask = if mask.val.testBit 2 then
      (if g = 0 then -4 else if g = 1 then 4 else 0) else 0 := by decide

theorem expected_gap_zero (w : Fin 8 → ℝ) :
    expectedGap w 0 = -4 * centralMass w := by
  simp (config := { decide := true }) [expectedGap, literal_gap_table, centralMass, Fin.sum_univ_succ]
  <;> ring

theorem expected_gap_one (w : Fin 8 → ℝ) :
    expectedGap w 1 = 4 * centralMass w := by
  simp (config := { decide := true }) [expectedGap, literal_gap_table, centralMass, Fin.sum_univ_succ]
  <;> ring

theorem expected_gap_two (w : Fin 8 → ℝ) : expectedGap w 2 = 0 := by
  simp [expectedGap, literal_gap_table, centralMass, Fin.sum_univ_succ]

/-- No table of genealogy probabilities is an input: these counts reduce the
literal unordered-pair merger enumerator on the four labelled blocks. -/
theorem kingman_history_counts : ∀ (s : Fin 2) (l r : Bool) (g : Fin 3),
    historyCount s l r g =
      if l = false ∧ r = false then 6
      else if g.val = s.val then (if l = true ∧ r = true then 1 else 3) else 0 := by
  decide

theorem kingman_history_totals : ∀ (s : Fin 2) (l r : Bool),
    historyTotal s l r = if l = false ∧ r = false then 18
      else if l = true ∧ r = true then 1 else 3 := by decide

theorem root_histories_exhaustive : ∀ (s : Fin 2) (l r : Bool),
    historyCount s l r 0 + historyCount s l r 1 + historyCount s l r 2 =
      historyTotal s l r := by decide

theorem protected_mass_zero (z w : ℝ) (g : Fin 3) :
    protectedMass 0 z w g = if g = 0 then 1-2*z*w/3 else z*w/3 := by
  fin_cases g <;>
    simp [protectedMass, historyProbability, kingman_history_counts,
      kingman_history_totals, bernoulli, Fintype.sum_bool] <;> ring

theorem protected_mass_one (z w : ℝ) (g : Fin 3) :
    protectedMass 1 z w g = if g = 1 then 1-2*z*w/3 else z*w/3 := by
  fin_cases g <;>
    simp [protectedMass, historyProbability, kingman_history_counts,
      kingman_history_totals, bernoulli, Fintype.sum_bool] <;> ring

theorem protected_gain_zero (z w p q : ℝ) (K : Fin 3 → Fin 8 → ℝ)
    (hp : centralMass (K 0) = p) (hq : centralMass (K 1) = q) :
    protectedGain 0 z w K = gainFormula p q (z*w) := by
  simp [protectedGain, protected_mass_zero, Fin.sum_univ_succ,
    expected_gap_zero, expected_gap_one, expected_gap_two, hp, hq, gainFormula]
  <;> ring

theorem protected_gain_one (z w p q : ℝ) (K : Fin 3 → Fin 8 → ℝ)
    (hp : centralMass (K 0) = p) (hq : centralMass (K 1) = q) :
    protectedGain 1 z w K = gainFormula q p (z*w) := by
  simp [protectedGain, protected_mass_one, Fin.sum_univ_succ,
    expected_gap_zero, expected_gap_one, expected_gap_two, hp, hq, gainFormula]
  <;> ring

theorem selected_survival_range (m M : ℝ) (hm : 0 ≤ m) (hlt : m < M) :
    0 < selectedSurvival m M ∧ selectedSurvival m M < 1 := by
  have hM : 0 < M := lt_of_le_of_lt hm hlt
  have hden : 0 < 2*(M+2*m) := by positivity
  constructor
  · unfold selectedSurvival
    exact div_pos (by positivity) hden
  · unfold selectedSurvival
    apply (div_lt_one hden).2
    linarith

theorem selected_gain (m M : ℝ) (hm : 0 ≤ m) (hlt : m < M) :
    gainFormula m M (selectedSurvival m M) = 2*(M-m)/3 := by
  have hden : M+2*m ≠ 0 := ne_of_gt (by linarith)
  unfold gainFormula selectedSurvival
  field_simp [hden]
  <;> ring

theorem positive_survival_factorization (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    0 < leftSurvival u ∧ leftSurvival u < 1 ∧
    0 < rightSurvival u ∧ rightSurvival u < 1 ∧
    leftSurvival u * rightSurvival u = u := by
  have hden : 0 < 1+u := by linarith
  refine ⟨by dsimp [leftSurvival]; positivity,
    by dsimp [leftSurvival]; linarith,
    by dsimp [rightSurvival]; positivity, ?_, ?_⟩
  · unfold rightSurvival
    exact (div_lt_one hden).2 (by linarith)
  · unfold leftSurvival rightSurvival
    field_simp [ne_of_gt hden]
    <;> ring

theorem finite_positive_branches (u epsilon : ℝ) (hu0 : 0 < u) (hu1 : u < 1)
    (he0 : 0 < epsilon) (he1 : epsilon < 1) :
    ∃ t r L : ℝ, 0 < t ∧ 0 < r ∧ 0 < L ∧
      Real.exp (-t) = leftSurvival u ∧ Real.exp (-r) = rightSurvival u ∧
      Real.exp (-L) = epsilon ∧ Real.exp (-t)*Real.exp (-r) = u := by
  obtain ⟨hl0, hl1, hr0, hr1, hprod⟩ := positive_survival_factorization u hu0 hu1
  refine ⟨-Real.log (leftSurvival u), -Real.log (rightSurvival u),
    -Real.log epsilon, neg_pos.mpr (Real.log_neg hl0 hl1),
    neg_pos.mpr (Real.log_neg hr0 hr1), neg_pos.mpr (Real.log_neg he0 he1), ?_, ?_, ?_, ?_⟩
  · simpa only [neg_neg] using Real.exp_log hl0
  · simpa only [neg_neg] using Real.exp_log hr0
  · simpa only [neg_neg] using Real.exp_log he0
  · simpa only [neg_neg, Real.exp_log hl0, Real.exp_log hr0] using hprod

/-- The failure case can be any distribution of contracted gene trees. The
universal score bound is enough; no failure-case coalescent formula is needed. -/
theorem finite_gain_bound (delta b : ℝ) (hd : 0 < delta) (hd1 : delta ≤ 1)
    (hb : -15 ≤ b) :
    delta/2 < finiteGain (delta/1000) (2*delta/3) b := by
  let e : ℝ := delta/1000
  let q : ℝ := 2*e-e^2
  have he0 : 0 ≤ e := by dsimp [e]; positivity
  have he1 : e ≤ 1/1000 := by dsimp [e]; linarith
  have hq0 : 0 ≤ q := by
    have hprod := mul_nonneg he0 (show 0 ≤ 2-e by linarith)
    dsimp [q]
    nlinarith
  have hq2 : q ≤ 2*e := by dsimp [q]; nlinarith [sq_nonneg e]
  have hmean : 2*delta/3 ≤ 2/3 := by linarith
  have hprod1 : q*(15+2*delta/3) ≤ q*(47/3) :=
    mul_le_mul_of_nonneg_left (by linarith) hq0
  have hprod2 : q*(47/3) ≤ (2*e)*(47/3) :=
    mul_le_mul_of_nonneg_right hq2 (by norm_num)
  have hbad : -15*q ≤ q*b := by
    have hmul := mul_le_mul_of_nonneg_left hb hq0
    nlinarith
  have hid : finiteGain (delta/1000) (2*delta/3) b =
      2*delta/3 + q*b-q*(2*delta/3) := by
    dsimp [finiteGain, q, e]
    ring
  rw [hid]
  dsimp [e] at hprod2
  nlinarith

theorem deterministic_finite_gap (b : ℝ) (hb : -15 ≤ b) :
    (3/10 : ℝ) < finiteGain (1/1000) (1/3) b := by
  unfold finiteGain
  nlinarith

theorem deterministic_protected_gap : gainFormula 0 1 (1/4) = (1/3 : ℝ) := by
  norm_num [gainFormula]

/-- Every strictly unequal pair of admissible size marginals has a finite
positive-branch witness with positive expected full-score improvement. -/
theorem unequal_marginals_witness (m M b : ℝ) (hm : 0 ≤ m) (hlt : m < M)
    (hM : M ≤ 1) (hb : -15 ≤ b) :
    0 < selectedSurvival m M ∧ selectedSurvival m M < 1 ∧
    0 < (M-m)/1000 ∧ (M-m)/1000 < 1 ∧
    (M-m)/2 < finiteGain ((M-m)/1000)
      (gainFormula m M (selectedSurvival m M)) b := by
  obtain ⟨hu0, hu1⟩ := selected_survival_range m M hm hlt
  have hd : 0 < M-m := sub_pos.mpr hlt
  have hd1 : M-m ≤ 1 := by linarith
  refine ⟨hu0, hu1, by positivity, by linarith, ?_⟩
  rw [selected_gain m M hm hlt]
  exact finite_gain_bound (M-m) b hd hd1 hb

theorem finite_genealogy_witness_zero (p q z w b : ℝ)
    (K : Fin 3 → Fin 8 → ℝ) (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1)
    (hp : centralMass (K 0) = p) (hq : centralMass (K 1) = q)
    (hzw : z*w = selectedSurvival p q) (hb : -15 ≤ b) :
    (q-p)/2 < finiteGain ((q-p)/1000) (protectedGain 0 z w K) b := by
  rw [protected_gain_zero z w p q K hp hq, hzw, selected_gain p q hp0 hpq]
  exact finite_gain_bound (q-p) b (by linarith) (by linarith) hb

theorem finite_genealogy_witness_one (p q z w b : ℝ)
    (K : Fin 3 → Fin 8 → ℝ) (hq0 : 0 ≤ q) (hqp : q < p) (hp1 : p ≤ 1)
    (hp : centralMass (K 0) = p) (hq : centralMass (K 1) = q)
    (hzw : z*w = selectedSurvival q p) (hb : -15 ≤ b) :
    (p-q)/2 < finiteGain ((p-q)/1000) (protectedGain 1 z w K) b := by
  rw [protected_gain_one z w p q K hp hq, hzw, selected_gain q p hq0 hqp]
  exact finite_gain_bound (p-q) b (by linarith) (by linarith) hb

theorem bad_mean_lower {Ω : Type*} [Fintype Ω] (species : Fin 2)
    (mu : Ω → ℝ) (G : Ω → SplitTree) (hmu : ∀ i, 0 ≤ mu i)
    (hnorm : ∑ i, mu i = 1) : -15 ≤ badMean species mu G := by
  have heach : ∀ i, (-15 : ℝ) ≤ (if species = 0 then
      (score (gene 1) (G i) : ℝ) - score (gene 0) (G i)
      else (score (gene 0) (G i) : ℝ) - score (gene 1) (G i)) := by
    intro i
    split_ifs <;> exact arbitrary_score_gap_lower _ _ _
  calc
    (-15 : ℝ) = ∑ i, mu i * (-15) := by rw [← Finset.sum_mul, hnorm]; ring
    _ ≤ badMean species mu G := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (heach i) (hmu i)

/-- This directly links literal scores, literal root histories, the two independent
long-branch events, and an arbitrary genuine probability law on their complement. -/
theorem finite_model_witness_zero {Ω : Type*} [Fintype Ω]
    (p q z w : ℝ) (K : Fin 3 → Fin 8 → ℝ) (mu : Ω → ℝ) (G : Ω → SplitTree)
    (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1)
    (hp : centralMass (K 0) = p) (hq : centralMass (K 1) = q)
    (hzw : z*w = selectedSurvival p q)
    (hmu : ∀ i, 0 ≤ mu i) (hnorm : ∑ i, mu i = 1) :
    (q-p)/2 < modelGain 0 z w ((q-p)/1000) K mu G := by
  exact finite_genealogy_witness_zero p q z w (badMean 0 mu G) K
    hp0 hpq hq1 hp hq hzw (bad_mean_lower 0 mu G hmu hnorm)

theorem finite_model_witness_one {Ω : Type*} [Fintype Ω]
    (p q z w : ℝ) (K : Fin 3 → Fin 8 → ℝ) (mu : Ω → ℝ) (G : Ω → SplitTree)
    (hq0 : 0 ≤ q) (hqp : q < p) (hp1 : p ≤ 1)
    (hp : centralMass (K 0) = p) (hq : centralMass (K 1) = q)
    (hzw : z*w = selectedSurvival q p)
    (hmu : ∀ i, 0 ≤ mu i) (hnorm : ∑ i, mu i = 1) :
    (p-q)/2 < modelGain 1 z w ((p-q)/1000) K mu G := by
  exact finite_genealogy_witness_one p q z w (badMean 1 mu G) K
    hq0 hqp hp1 hp hq hzw (bad_mean_lower 1 mu G hmu hnorm)

/-- The original species tree loses the empirical score once the empirical
mean gain differs from its positive population mean by less than half of it.
Applying the strong law to bounded iid scores is standard background. -/
theorem positive_gap_stable (population empirical : ℝ) (hp : 0 < population)
    (he : |empirical-population| < population/2) : 0 < empirical := by
  have h := (abs_lt.mp he).1
  linarith

end SizeContraction
