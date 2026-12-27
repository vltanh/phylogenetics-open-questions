module
public import AlloppPrior.Defs

@[expose] public section

namespace AlloppPrior
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

private lemma choose_zero_of_not_two (n : ℕ) (hn : ¬ 2 ≤ n) : n.choose 2 = 0 :=
  Nat.choose_eq_zero_of_lt (by omega)

lemma legal_diploid {d i : ℕ} (hi : i < d.choose 2) : 2 ≤ d := by
  by_contra h
  rw [choose_zero_of_not_two d h] at hi
  omega

/-- Every actual event strictly decreases the finite potential. -/
theorem potential_decreases {d t : ℕ} {e : Event} (hd : 1 ≤ d) (he : legal d t e) :
    nextD d e + 3 * nextT t e < d + 3 * t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  cases e with
  | diploid i =>
      have h := legal_diploid he
      simp only [nextD, nextT]
      omega
  | tetraploid i =>
      have h := legal_diploid he
      simp only [nextD, nextT]
      omega
  | hybrid i =>
      simp only [legal] at he
      simp only [nextD, nextT]
      omega

/-- The three event counts determine the dimension and bound every history. -/
theorem history_counts {d t : ℕ} {es : List Event} (h : ValidHistory d t es) :
    diploidCount es + 1 = d + 2 * hybridCount es ∧
    tetraploidCount es + hybridCount es = t ∧
    es.length = diploidCount es + tetraploidCount es + hybridCount es := by
  induction h with
  | stop => simp [diploidCount, tetraploidCount, hybridCount]
  | @step d t e es hd he h ih =>
      cases e with
      | diploid i =>
          have hi : 2 ≤ d := legal_diploid he
          simp only [nextD, nextT] at ih
          simp only [diploidCount, tetraploidCount, hybridCount, List.filter_cons,
            List.length_cons, Bool.false_eq_true, ite_false, ite_true] at *
          omega
      | tetraploid i =>
          have hi : 2 ≤ t := legal_diploid he
          simp only [nextD, nextT] at ih
          simp only [diploidCount, tetraploidCount, hybridCount, List.filter_cons,
            List.length_cons, Bool.false_eq_true, ite_false, ite_true] at *
          omega
      | hybrid i =>
          have hi : 0 < t := by simpa [legal] using (lt_of_le_of_lt (Nat.zero_le i) he)
          simp only [nextD, nextT] at ih
          simp only [diploidCount, tetraploidCount, hybridCount, List.filter_cons,
            List.length_cons, Bool.false_eq_true, ite_false, ite_true] at *
          omega

theorem history_dimension {d t : ℕ} {es : List Event} (h : ValidHistory d t es) :
    es.length + 1 = d + t + 2 * hybridCount es ∧ es.length + 1 ≤ d + 3 * t := by
  obtain ⟨hD, hT, hL⟩ := history_counts h
  omega

theorem totalRate_pos {a theta : ℝ} (ha : 0 < a) (htheta : 0 < theta)
    {d t : ℕ} (hd : 1 ≤ d) (hstop : ¬ (d = 1 ∧ t = 0)) :
    0 < totalRate a theta d t := by
  have hnD : 0 ≤ (d.choose 2 : ℝ) := Nat.cast_nonneg _
  have hnT : 0 ≤ (t.choose 2 : ℝ) := Nat.cast_nonneg _
  have hnt : 0 ≤ (t : ℝ) := Nat.cast_nonneg _
  unfold totalRate
  by_cases ht : t = 0
  · subst t
    have hd2 : 2 ≤ d := by omega
    have hp : 0 < (d.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hd2
    simpa using mul_pos ha hp
  · have hp : 0 < (t : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ht
    nlinarith [mul_nonneg ha.le hnD, mul_pos htheta hp]

/-- All indexed choices at an active state have exactly total mass one. -/
theorem outgoing_mass {a theta : ℝ} (ha : 0 < a) (htheta : 0 < theta)
    {d t : ℕ} (hd : 1 ≤ d) (hstop : ¬ (d = 1 ∧ t = 0)) :
    (∑ _i ∈ Finset.range (d.choose 2), a / totalRate a theta d t) +
    (∑ _i ∈ Finset.range (t.choose 2), 2 / totalRate a theta d t) +
    (∑ _i ∈ Finset.range t, theta / totalRate a theta d t) = 1 := by
  have hq := (totalRate_pos ha htheta hd hstop).ne'
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp
  unfold totalRate
  ring

/-- Actual continuous waiting densities integrate to one in every dimension. -/
theorem clock_normalized (qs : List ℝ) (hqs : ∀ q ∈ qs, 0 < q) : clockIntegral qs = 1 := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
      have hq : 0 < q := hqs q (by simp)
      have htail : ∀ r ∈ qs, 0 < r := by intro r hr; exact hqs r (by simp [hr])
      simp only [clockIntegral, ih htail, mul_one]
      exact lintegral_exponentialPDF_eq_one hq

/-- Integrating the true rate-times-survival event density gives its jump weight. -/
theorem event_density_integral {q c : ℝ} (hq : 0 < q) :
    (∫⁻ x : ℝ, eventDensity q c x) = ENNReal.ofReal (c / q) := by
  unfold eventDensity
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_exponentialPDF_eq_one hq, mul_one]

/-- The density really is c exp(-q x) on nonnegative gaps. -/
theorem event_density_formula {q c x : ℝ} (hq : 0 < q) (hc : 0 ≤ c) (hx : 0 ≤ x) :
    eventDensity q c x = ENNReal.ofReal (c * Real.exp (-(q * x))) := by
  rw [eventDensity, exponentialPDF_of_nonneg hx,
    ← ENNReal.ofReal_mul (div_nonneg hc hq.le)]
  congr 1
  field_simp


/-- The full continuous density is strictly positive in every matching gap dimension. -/
theorem path_density_positive {scale a theta : ℝ}
    (hs : 0 < scale) (ha : 0 < a) (htheta : 0 < theta)
    (d t : ℕ) (es : List Event) (xs : List ℝ) (hlen : es.length = xs.length) :
    0 < pathDensity scale a theta d t es xs := by
  induction es generalizing d t xs with
  | nil =>
      cases xs <;> simp [pathDensity] at hlen ⊢
  | cons e es ih =>
      cases xs with
      | nil => simp at hlen
      | cons x xs =>
          have hc : 0 < eventRate a theta e := by cases e <;> simp [eventRate, ha, htheta]
          simp only [pathDensity]
          exact mul_pos (mul_pos (mul_pos hs hc) (Real.exp_pos _))
            (ih (nextD d e) (nextT t e) xs (by simpa using hlen))

end AlloppPrior
