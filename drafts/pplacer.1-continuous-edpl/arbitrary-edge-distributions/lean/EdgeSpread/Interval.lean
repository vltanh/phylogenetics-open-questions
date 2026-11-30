import EdgeSpread.Defs

open MeasureTheory
namespace EdgeSpread

/-- The interval chord majorant of absolute difference. -/
lemma chord_bound (L x y : ℝ) (hx : x ∈ Set.Icc 0 L)
    (hy : y ∈ Set.Icc 0 L) :
    L*|x-y| ≤ L*(x+y)-2*x*y := by
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hy.2)]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith [mul_nonneg hy.1 (sub_nonneg.mpr hx.2)]

lemma coordinate_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (L : ℝ) (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc 0 L) :
    Integrable (fun x : ℝ => x) μ :=
  Integrable.of_mem_Icc 0 L measurable_id.aemeasurable hμ

lemma product_support (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (L : ℝ) (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc 0 L) :
    ∀ᵐ z : ℝ × ℝ ∂μ.prod μ,
      z.1 ∈ Set.Icc 0 L ∧ z.2 ∈ Set.Icc 0 L := by
  apply (Measure.ae_prod_iff_ae_ae
    ((measurableSet_Icc.preimage measurable_fst).inter
      (measurableSet_Icc.preimage measurable_snd))).2
  filter_upwards [hμ] with x hx
  filter_upwards [hμ] with y hy
  exact ⟨hx,hy⟩

/-- Bounded probability laws have a mean in the same interval. -/
theorem mean_mem_interval (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (L : ℝ) (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc 0 L) :
    mean μ ∈ Set.Icc 0 L := by
  constructor
  · exact integral_nonneg_of_ae (hμ.mono fun _ hx => hx.1)
  · have h := integral_mono_ae (coordinate_integrable μ L hμ)
        (integrable_const L) (hμ.mono fun _ hx => hx.2)
    simpa [mean] using h

/-- Gini mean difference is nonnegative, with no continuity or density hypothesis. -/
theorem gini_nonnegative (μ : Measure ℝ) : 0 ≤ gini μ := by
  exact integral_nonneg fun _ => abs_nonneg _

/-- Sharp bound for every Borel probability measure supported on an interval. -/
theorem gini_upper (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (L : ℝ) (hL : 0 < L) (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc 0 L) :
    gini μ ≤ 2*mean μ*(L-mean μ)/L := by
  have hi := coordinate_integrable μ L hμ
  have hfst := hi.comp_fst μ
  have hsnd := hi.comp_snd μ
  have habs := (hfst.sub hsnd).abs
  have hprod := hi.mul_prod hi
  have hchord := integral_mono_ae (habs.const_mul L)
      (((hfst.add hsnd).const_mul L).sub (hprod.const_mul 2))
      ((product_support μ L hμ).mono fun z hz => by
        simpa [mul_assoc] using chord_bound L z.1 z.2 hz.1 hz.2)
  have heval :
      (∫ z : ℝ × ℝ, L*(z.1+z.2)-2*(z.1*z.2) ∂μ.prod μ) =
        2*mean μ*(L-mean μ) := by
    have hsplit := integral_sub ((hfst.add hsnd).const_mul L) (hprod.const_mul 2)
    change (∫ z : ℝ × ℝ, L*(z.1+z.2)-2*(z.1*z.2) ∂μ.prod μ) = _ at hsplit
    rw [hsplit]
    rw [integral_const_mul, integral_const_mul]
    simp only [Pi.add_apply, integral_add hfst hsnd]
    have hfirst : (∫ z : ℝ × ℝ, z.1 ∂μ.prod μ) = ∫ x, x ∂μ := by
      simpa only [probReal_univ, one_smul] using
        (integral_fun_fst (μ := μ) (ν := μ) (fun x : ℝ => x))
    have hsecond : (∫ z : ℝ × ℝ, z.2 ∂μ.prod μ) = ∫ x, x ∂μ := by
      simpa only [probReal_univ, one_smul] using
        (integral_fun_snd (μ := μ) (ν := μ) (fun x : ℝ => x))
    have hpair : (∫ z : ℝ × ℝ, z.1*z.2 ∂μ.prod μ) = (∫ x, x ∂μ) * (∫ x, x ∂μ) := by
      simpa only using (integral_prod_mul (μ := μ) (ν := μ) (fun x : ℝ => x) (fun x : ℝ => x))
    rw [hfirst, hsecond, hpair]
    unfold mean
    ring
  have hscaled : L*gini μ ≤ 2*mean μ*(L-mean μ) := by
    calc
      L*gini μ = ∫ z : ℝ × ℝ, L*|z.1-z.2| ∂μ.prod μ := by
        rw [integral_const_mul]
        rfl
      _ ≤ ∫ z : ℝ × ℝ, L*(z.1+z.2)-2*(z.1*z.2) ∂μ.prod μ := hchord
      _ = 2*mean μ*(L-mean μ) := heval
  exact (le_div_iff₀ hL).2 (by simpa [mul_comm] using hscaled)

lemma integral_endpointLaw (L q : ℝ) (hq : q ∈ Set.Icc 0 1)
    (f : ℝ → ℝ) :
    (∫ x, f x ∂endpointLaw L q) = (1-q)*f 0+q*f L := by
  have h0 : Integrable f (Measure.dirac (0:ℝ)) := integrable_dirac (by simp)
  have h1 : Integrable f (Measure.dirac L) := integrable_dirac (by simp)
  unfold endpointLaw
  rw [integral_add_measure (h0.smul_measure (by simp)) (h1.smul_measure (by simp))]
  simp [ENNReal.toReal_ofReal (sub_nonneg.mpr hq.2),
    ENNReal.toReal_ofReal hq.1, smul_eq_mul]

theorem endpointLaw_probability (L q : ℝ) (hq : q ∈ Set.Icc 0 1) :
    IsProbabilityMeasure (endpointLaw L q) := by
  constructor
  simp only [endpointLaw, Measure.add_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hq.2) hq.1]
  norm_num

theorem endpointLaw_support (L q : ℝ) (hL : 0 ≤ L) :
    ∀ᵐ x ∂endpointLaw L q, x ∈ Set.Icc 0 L := by
  rw [endpointLaw, ae_add_measure_iff]
  constructor
  · apply Measure.ae_smul_measure
    exact (ae_dirac_iff measurableSet_Icc).2 ⟨le_rfl,hL⟩
  · apply Measure.ae_smul_measure
    exact (ae_dirac_iff measurableSet_Icc).2 ⟨hL,le_rfl⟩

/-- The endpoint mixture attains the interval bound at its own mean. -/
theorem endpoint_exact (L q : ℝ) (hL : 0 ≤ L) (hq : q ∈ Set.Icc 0 1) :
    mean (endpointLaw L q) = q*L ∧
    gini (endpointLaw L q) = 2*q*(1-q)*L := by
  letI := endpointLaw_probability L q hq
  have hi := coordinate_integrable (endpointLaw L q) L (endpointLaw_support L q hL)
  constructor
  · simp [mean, integral_endpointLaw L q hq]
  · unfold gini
    have habs : Integrable (fun z : ℝ × ℝ => |z.1-z.2|)
        ((endpointLaw L q).prod (endpointLaw L q)) := ((hi.comp_fst _).sub (hi.comp_snd _)).abs
    rw [integral_prod _ habs]
    simp_rw [integral_endpointLaw L q hq]
    simp only [sub_self, abs_zero, zero_sub, abs_neg, sub_zero, abs_of_nonneg hL]
    ring

/-- A point mass attains the zero lower bound, at every possible mean. -/
theorem dirac_exact (m : ℝ) :
    mean (Measure.dirac m) = m ∧ gini (Measure.dirac m) = 0 := by
  simp [mean, gini, Measure.dirac_prod_dirac]

/-- Every prescribed feasible mean has an attaining upper-endpoint law. -/
theorem upper_attainment (L m : ℝ) (hL : 0 < L) (hm : m ∈ Set.Icc 0 L) :
    IsProbabilityMeasure (endpointLaw L (m/L)) ∧
    (∀ᵐ x ∂endpointLaw L (m/L), x ∈ Set.Icc 0 L) ∧
    mean (endpointLaw L (m/L)) = m ∧
    gini (endpointLaw L (m/L)) = 2*m*(L-m)/L := by
  have hq : m/L ∈ Set.Icc 0 1 :=
    ⟨div_nonneg hm.1 hL.le, (div_le_one hL).2 hm.2⟩
  have he := endpoint_exact L (m/L) hL.le hq
  refine ⟨endpointLaw_probability L (m/L) hq,
    endpointLaw_support L (m/L) hL.le, ?_, ?_⟩
  · rw [he.1]
    field_simp [ne_of_gt hL]
  · rw [he.2]
    field_simp [ne_of_gt hL]
    <;> ring

end EdgeSpread
