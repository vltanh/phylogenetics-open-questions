import ConcordanceAlpha.Bounds

namespace ConcordanceAlpha

open MeasureTheory Set

lemma rowKernel_measurable (ss : List UrnStep) : Measurable (fun a : ℝ => rowKernel a ss) := by
  induction ss with
  | nil => simp only [rowKernel]; fun_prop
  | cons s ss ih =>
      change Measurable (fun a : ℝ => s.kernel a * rowKernel a ss)
      have hs : Measurable (fun a : ℝ => s.kernel a) := by
        unfold UrnStep.kernel
        fun_prop
      exact hs.mul ih

lemma evidence_measurable {ι : Type*} [Fintype ι] (M : Model ι) :
    Measurable (Evidence M) := by
  unfold Evidence
  apply Finset.measurable_sum
  intro i _
  exact measurable_const.mul (rowKernel_measurable (M.row i))

/-- Integrability is invariant under positive two-sided multiplicative bounds. -/
lemma integrableOn_iff_of_bounds {f g : ℝ → ℝ} {s : Set ℝ} {c C : ℝ}
    (hs : MeasurableSet s) (hf : Measurable f) (hg : Measurable g)
    (hc : 0 < c) (hC : 0 < C)
    (hfn : ∀ x ∈ s, 0 ≤ f x) (hgn : ∀ x ∈ s, 0 ≤ g x)
    (hb : ∀ x ∈ s, c * g x ≤ f x ∧ f x ≤ C * g x) :
    IntegrableOn f s ↔ IntegrableOn g s := by
  change Integrable f (volume.restrict s) ↔ Integrable g (volume.restrict s)
  constructor
  · intro hi
    have hcg : Integrable (fun x => c * g x) (volume.restrict s) := by
      apply hi.mono_nonneg (measurable_const.mul hg).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem hs] with x hx
        exact mul_nonneg hc.le (hgn x hx)
      · filter_upwards [ae_restrict_mem hs] with x hx
        exact (hb x hx).1
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc.ne') g).mp hcg
  · intro hi
    apply (hi.const_mul C).mono_nonneg hf.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hs] with x hx
      exact hfn x hx
    · filter_upwards [ae_restrict_mem hs] with x hx
      exact (hb x hx).2

lemma positive_domain_split : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
  ext x
  simp only [mem_union, mem_Ioc, mem_Ioi]
  constructor
  · intro h
    rcases h with h | h
    · exact h.1
    · linarith
  · intro h
    by_cases hx : x ≤ 1
    · exact Or.inl ⟨h, hx⟩
    · exact Or.inr (lt_of_not_ge hx)

/-- Main endpoint criterion. No asymptotic or regular-variation assumption on h is needed. -/
theorem posterior_integrable_iff {ι : Type*} [Fintype ι] {M : Model ι} {d : ℕ}
    (hv : Valid M) (hm : MinimumExponent M d) (h : ℝ → ℝ)
    (hh : Measurable h) (hn : ∀ a : ℝ, 0 < a → 0 ≤ h a) :
    IntegrableOn (fun a => h a * Evidence M a) (Ioi 0) ↔
      IntegrableOn (fun a => h a * a ^ d) (Ioc 0 1) ∧ IntegrableOn h (Ioi 1) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hb₀⟩ := evidence_small_bounds hv hm
  obtain ⟨cTail, CTail, hcTail, hCTail, hbTail⟩ := evidence_large_bounds hv hm
  have hmE := evidence_measurable M
  have hs : IntegrableOn (fun a => h a * Evidence M a) (Ioc 0 1) ↔
      IntegrableOn (fun a => h a * a ^ d) (Ioc 0 1) := by
    apply integrableOn_iff_of_bounds measurableSet_Ioc (hh.mul hmE)
      (hh.mul (measurable_id.pow_const d)) hc₀ hC₀
    · intro a ha
      exact mul_nonneg (hn a ha.1) (evidence_nonneg hv ha.1)
    · intro a ha
      exact mul_nonneg (hn a ha.1) (pow_nonneg ha.1.le d)
    · intro a ha
      have hbound := hb₀ a ha.1 ha.2
      have hpos := hn a ha.1
      constructor
      · calc
          c₀ * (h a * a ^ d) = h a * (c₀ * a ^ d) := by ring
          _ ≤ h a * Evidence M a := mul_le_mul_of_nonneg_left hbound.1 hpos
      · calc
          h a * Evidence M a ≤ h a * (C₀ * a ^ d) :=
            mul_le_mul_of_nonneg_left hbound.2 hpos
          _ = C₀ * (h a * a ^ d) := by ring
  have hl : IntegrableOn (fun a => h a * Evidence M a) (Ioi 1) ↔
      IntegrableOn h (Ioi 1) := by
    apply integrableOn_iff_of_bounds measurableSet_Ioi (hh.mul hmE) hh hcTail hCTail
    · intro a ha
      exact mul_nonneg (hn a (lt_trans zero_lt_one ha)) (evidence_nonneg hv (lt_trans zero_lt_one ha))
    · intro a ha
      exact hn a (lt_trans zero_lt_one ha)
    · intro a ha
      have hbound := hbTail a (le_of_lt ha)
      have hpos := hn a (lt_trans zero_lt_one ha)
      constructor
      · calc
          cTail * h a = h a * cTail := by ring
          _ ≤ h a * Evidence M a := mul_le_mul_of_nonneg_left hbound.1 hpos
      · calc
          h a * Evidence M a ≤ h a * CTail := mul_le_mul_of_nonneg_left hbound.2 hpos
          _ = CTail * h a := by ring
  rw [← positive_domain_split, integrableOn_union, hs, hl]

/-- If one topology has positive likelihood for every gene, no improper hyperprior is rescued. -/
theorem exponent_zero_propriety {ι : Type*} [Fintype ι] {M : Model ι}
    (hv : Valid M) (hm : MinimumExponent M 0) (h : ℝ → ℝ)
    (hh : Measurable h) (hn : ∀ a : ℝ, 0 < a → 0 ≤ h a) :
    IntegrableOn (fun a => h a * Evidence M a) (Ioi 0) ↔ IntegrableOn h (Ioi 0) := by
  rw [posterior_integrable_iff hv hm h hh hn]
  simp only [pow_zero, mul_one]
  rw [← integrableOn_union, positive_domain_split]

/-- A finite normalizing integral is positive exactly when the hyperprior has positive support mass. -/
theorem normalizer_positive_iff {ι : Type*} [Fintype ι] {M : Model ι} {d : ℕ}
    (hv : Valid M) (hm : MinimumExponent M d) (h : ℝ → ℝ)
    (hn : ∀ a : ℝ, 0 < a → 0 ≤ h a)
    (hi : IntegrableOn (fun a => h a * Evidence M a) (Ioi 0)) :
    (0 < ∫ a in Ioi (0 : ℝ), h a * Evidence M a) ↔
      0 < volume (Function.support h ∩ Ioi (0 : ℝ)) := by
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun a => h a * Evidence M a) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    exact mul_nonneg (hn a ha) (evidence_nonneg hv ha)
  have hsupp : Function.support (fun a => h a * Evidence M a) ∩ Ioi (0 : ℝ) =
      Function.support h ∩ Ioi (0 : ℝ) := by
    ext a
    by_cases ha : 0 < a
    · have he : Evidence M a ≠ 0 := (evidence_pos hv hm ha).ne'
      simp [Function.support, ha, mul_ne_zero_iff, he]
    · simp [ha]
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg hi, hsupp]

end ConcordanceAlpha
