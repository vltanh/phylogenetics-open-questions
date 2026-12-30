import PopulationPhase.Defs

noncomputable section

namespace PopulationPhase

lemma survival_pos (θ x : ℝ) : 0 < survival θ x := Real.exp_pos _

lemma survival_le_one {θ x : ℝ} (hθ : 0 ≤ θ) (hx : 0 ≤ x) :
    survival θ x ≤ 1 := by
  unfold survival
  exact Real.exp_le_one_iff.mpr (by nlinarith)

lemma half_survival_sq (θ x : ℝ) :
    Real.exp (-θ * x / 2) ^ 2 = survival θ x := by
  unfold survival
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

lemma rootCoefficient_pos {z : ℝ} (hz : Tilt z) : 0 < rootCoefficient z := by
  unfold rootCoefficient
  have : 0 < 1 - z := by linarith [hz.2]
  have : 0 < 1 + z := by linarith [hz.1]
  positivity

lemma rootCoefficient_lower {z : ℝ} (hz : Tilt z) : 1 / 3 ≤ rootCoefficient z := by
  have hz0 : 0 ≤ z := hz.1.le
  have hp : 0 ≤ 1 / (1 + z) := by positivity
  have hm : 0 ≤ 1 / (1 - z) := by have := hz.2; positivity
  unfold rootCoefficient
  linarith

lemma rootCoefficient_upper {z : ℝ} (hz : Tilt z) :
    rootCoefficient z ≤ (2 + 1 / (1 - z)) / 3 := by
  have hp : 0 < 1 + z := by linarith [hz.1]
  have hf : 1 / (1 + z) ≤ 1 := (div_le_one hp).mpr (by linarith [hz.1])
  unfold rootCoefficient
  linarith

lemma dividedExp_nonneg {θ x z : ℝ} (hx : 0 ≤ x) :
    0 ≤ dividedExp θ x z := by
  unfold dividedExp
  split_ifs with heq
  · exact mul_nonneg hx (le_of_lt (survival_pos θ x))
  · rcases lt_or_gt_of_ne (Ne.symm heq) with hlt | hgt
    · have he : Real.exp (-z * x) ≤ survival θ x := by
        unfold survival
        exact Real.exp_le_exp.mpr (by nlinarith)
      exact div_nonneg_of_nonpos (sub_nonpos.mpr he) (by linarith)
    · have he : survival θ x ≤ Real.exp (-z * x) := by
        unfold survival
        exact Real.exp_le_exp.mpr (by nlinarith)
      exact div_nonneg (sub_nonneg.mpr he) (by linarith)

lemma mgf_lower {θ x z : ℝ} (hθ : 0 ≤ θ) (hx : 0 ≤ x) (hz : Tilt z) :
    survival θ x / 3 ≤ mgf θ x z := by
  have he : 0 ≤ θ / (1 + z) * dividedExp θ x z := by
    exact mul_nonneg (div_nonneg hθ (by linarith [hz.1])) (dividedExp_nonneg hx)
  have hr := mul_le_mul_of_nonneg_left (rootCoefficient_lower hz)
    (le_of_lt (survival_pos θ x))
  unfold mgf
  linarith

lemma mgf_split {θ x z : ℝ} (hne : z ≠ θ) :
    mgf θ x z =
      θ / ((1 + z) * (θ - z)) * (Real.exp (-z * x) - survival θ x) +
      survival θ x * rootCoefficient z := by
  simp only [mgf, dividedExp, if_neg hne, div_eq_mul_inv, mul_inv_rev]
  ring

lemma coefficient_nonempty (θ x : ℝ) :
    {y : ℝ | ∃ z : ℝ, Tilt z ∧ y = mgf θ x z}.Nonempty := by
  exact ⟨mgf θ x (1 / 2), 1 / 2, by norm_num [Tilt], rfl⟩

lemma coefficient_bddBelow {θ x : ℝ} (hθ : 0 ≤ θ) (hx : 0 ≤ x) :
    BddBelow {y : ℝ | ∃ z : ℝ, Tilt z ∧ y = mgf θ x z} := by
  refine ⟨survival θ x / 3, ?_⟩
  rintro y ⟨z, hz, rfl⟩
  exact mgf_lower hθ hx hz

lemma coefficient_le {θ x z : ℝ} (hθ : 0 ≤ θ) (hx : 0 ≤ x) (hz : Tilt z) :
    steacCoefficient θ x ≤ mgf θ x z := by
  exact csInf_le (coefficient_bddBelow hθ hx) ⟨z, hz, rfl⟩

lemma le_coefficient {θ x L : ℝ}
    (h : ∀ z, Tilt z → L ≤ mgf θ x z) : L ≤ steacCoefficient θ x := by
  refine le_csInf (coefficient_nonempty θ x) ?_
  rintro y ⟨z, hz, rfl⟩
  exact h z hz

lemma coefficient_pos {θ x : ℝ} (hθ : 0 ≤ θ) (hx : 0 ≤ x) :
    0 < steacCoefficient θ x := by
  have hl := le_coefficient (fun z hz => mgf_lower hθ hx hz)
  exact lt_of_lt_of_le (div_pos (survival_pos θ x) (by norm_num)) hl

lemma plurality_pos {q : ℝ} (hq : 0 < q) : 0 < plurality q := by
  have := Real.sqrt_nonneg ((q / 3) * (1 - 2 * q / 3))
  unfold plurality
  positivity

/-- Elementary bounds retaining the square-root scale of the plurality coefficient. -/
theorem plurality_bounds {q y : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hy : 0 ≤ y) (hyq : y ^ 2 = q) :
    2 * y / 3 ≤ plurality q ∧ plurality q ≤ 2 * y := by
  have hsecond : 0 ≤ 1 - 2 * q / 3 := by linarith
  have hi : 0 ≤ (q / 3) * (1 - 2 * q / 3) := mul_nonneg (by positivity) hsecond
  have hs := Real.sq_sqrt hi
  have hn := Real.sqrt_nonneg ((q / 3) * (1 - 2 * q / 3))
  have hprod : 0 ≤ q * (1 - q) := mul_nonneg hq0 (sub_nonneg.mpr hq1)
  have hy1 : y ≤ 1 := by nlinarith
  have hq_y : q ≤ y := by nlinarith [mul_nonneg hy (sub_nonneg.mpr hy1)]
  have hsl : y / 3 ≤ Real.sqrt ((q / 3) * (1 - 2 * q / 3)) := by
    nlinarith
  have hsu : Real.sqrt ((q / 3) * (1 - 2 * q / 3)) ≤ 2 * y / 3 := by
    nlinarith
  constructor <;> unfold plurality <;> nlinarith

theorem plurality_boundary_lower {q u : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 16)
    (hu : 0 ≤ u) (huq : u ^ 2 = q) : 9 * u / 8 ≤ plurality q := by
  have hsecond : 0 ≤ 1 - 2 * q / 3 := by linarith
  have hi : 0 ≤ (q / 3) * (1 - 2 * q / 3) := mul_nonneg (by positivity) hsecond
  have hs := Real.sq_sqrt hi
  have hn := Real.sqrt_nonneg ((q / 3) * (1 - 2 * q / 3))
  have hprod : 0 ≤ q * (1 / 16 - q) := mul_nonneg hq0 (sub_nonneg.mpr hq)
  have hsl : 9 * u / 16 ≤ Real.sqrt ((q / 3) * (1 - 2 * q / 3)) := by
    nlinarith
  unfold plurality
  linarith

lemma exp_decay_bound {c d x : ℝ} (hc : 0 < c)
    (h : Real.log (6 * c) ≤ d * x) :
    c * Real.exp (-d * x) ≤ 1 / 6 := by
  have he : Real.exp (-d * x) ≤ Real.exp (-Real.log (6 * c)) := by
    apply Real.exp_le_exp.mpr
    linarith
  have hv : Real.exp (-Real.log (6 * c)) = 1 / (6 * c) := by
    rw [Real.exp_neg, Real.exp_log (by positivity)]
    rfl
  rw [hv] at he
  calc
    c * Real.exp (-d * x) ≤ c * (1 / (6 * c)) :=
      mul_le_mul_of_nonneg_left he hc.le
    _ = 1 / 6 := by field_simp [hc.ne']; ring

lemma coefficient_order_exponent {θ x : ℝ} (hθ : 0 ≤ θ) (hx : 0 ≤ x)
    (h : steacCoefficient θ x < plurality (survival θ x)) :
    pluralityExponent θ x < steacExponent θ x := by
  unfold pluralityExponent steacExponent
  exact neg_lt_neg (Real.strictMonoOn_log (coefficient_pos hθ hx)
    (plurality_pos (survival_pos θ x)) h)

lemma exponent_order_coefficient {θ x : ℝ} (hθ : 0 ≤ θ) (hx : 0 ≤ x)
    (h : plurality (survival θ x) < steacCoefficient θ x) :
    steacExponent θ x < pluralityExponent θ x := by
  unfold pluralityExponent steacExponent
  exact neg_lt_neg (Real.strictMonoOn_log (plurality_pos (survival_pos θ x))
    (coefficient_pos hθ hx) h)

end PopulationPhase
