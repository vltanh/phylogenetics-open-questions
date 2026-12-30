module

public import RootBlob.ProcessRaw

@[expose] public section

noncomputable section

namespace RootBlob.Process

variable {E : Type*} [Fintype E]

open MeasureTheory

variable [DecidableEq E] {Ω : Type*} [MeasurableSpace Ω]

namespace Network

variable (N : Network E Ω)

theorem measurable_transition (z a b : E) : Measurable fun ω => redirect z (N.row ω z) a b := by
  by_cases h : a = z
  · simpa [redirect, h] using N.measurable z b
  · simp [redirect, h, measurable_const]

theorem measurable_run (l : List E) (a b c d : E) :
    Measurable fun ω => (N.walk ω l).run a b c d := by
  induction l generalizing a b c d with
  | nil => exact measurable_const
  | cons z l ih =>
    have hm : Measurable fun ω =>
        route (redirect z (N.row ω z)) (N.walk ω l).run a b c d := by
      unfold route quartetForm
      refine Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun j _ =>
        Finset.measurable_sum _ (fun k _ => Finset.measurable_sum _ (fun r _ => ?_))))
      exact ((((N.measurable_transition z a i).mul (N.measurable_transition z b j)).mul
        (N.measurable_transition z c k)).mul (N.measurable_transition z d r)).mul (ih i j k r)
    simp only [walk, Plan.run, waitIn]
    refine (measurable_const.mul hm).add (measurable_const.mul ?_)
    unfold resolve
    split_ifs <;> first | exact hm | exact measurable_const

theorem measurable_push (z : E) (g : Ω → Weights E) (hg : ∀ a, Measurable fun ω => g ω a)
    (b : E) : Measurable fun ω => push (g ω) (redirect z (N.row ω z)) b := by
  exact Finset.measurable_sum _ (fun i _ => (hg i).mul (N.measurable_transition z i b))

theorem measurable_contrast (l : List E) (g d : Ω → Weights E)
    (hg : ∀ a, Measurable fun ω => g ω a) (hd : ∀ a, Measurable fun ω => d ω a) :
    Measurable fun ω => (N.walk ω l).contrast (g ω) (d ω) := by
  induction l generalizing g d with
  | nil => exact measurable_const
  | cons z l ih =>
    simp only [walk, Plan.contrast]
    exact (measurable_const.mul (((hd z).sub (hg z)).pow_const 2)).add
      (ih _ _ (N.measurable_push z g hg) (N.measurable_push z d hd))

theorem walk_cost (ω : Ω) (l : List E) : (N.walk ω l).cost = (l.map N.length).sum := by
  induction l with
  | nil => rfl
  | cons z l ih => simp [walk, Plan.cost, ih]

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem integrable_run (l : List E) (a b c d : E) :
    Integrable (fun ω => (N.walk ω l).run a b c d) μ := by
  refine (integrable_const (1 : ℝ)).mono' (N.measurable_run l a b c d).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  have h := (N.walk ω l).good
  rw [Real.norm_of_nonneg (h.positive _ _ _ _).le]
  exact (h.upper _ _ _ _).trans (sub_le_self _ (by positivity))

/-- `thm:entrance` The occupancy contrast is integrable under the locus law. -/
theorem integrable_contrast (u v : E) :
    Integrable (fun ω => (N.walk ω N.order).contrast (point u) (point v)) μ := by
  let S := Real.exp (-(N.order.map N.length).sum)
  have hs : 0 < 2 / 3 * S := by unfold S; positivity
  refine (integrable_const (1 / (2 / 3 * S))).mono_nonneg
    (N.measurable_contrast N.order (fun _ => point u) (fun _ => point v)
      (fun _ => measurable_const) (fun _ => measurable_const)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => (N.walk ω N.order).contrast_nonneg _ _)
    (Filter.Eventually.of_forall fun ω => ?_)
  have h := (N.walk ω N.order).entrance_bounds u v
  rw [N.walk_cost] at h
  rw [le_div_iff₀' hs]
  dsimp [S] at *
  linarith [h.1, h.2.1]

omit [IsProbabilityMeasure μ] in
theorem matching_integral (u v : E) :
    N.matching μ u v = ∫ ω, (N.walk ω N.order).run u u v v ∂μ := by
  simp only [matching, N.raw_eq]

/-- `thm:entrance` Locus integration gives lower and upper bounds at the entrances. -/
theorem matching_bounds (u v : E) :
    1 / 3 + 2 / 3 * Real.exp (-(N.order.map N.length).sum) *
      (∫ ω, (N.walk ω N.order).contrast (point u) (point v) ∂μ) ≤ N.matching μ u v ∧
    N.matching μ u v ≤ 1 - 2 * Real.exp (-(N.order.map N.length).sum) / 3 := by
  let f := fun ω => (N.walk ω N.order).run u u v v
  let c := fun ω => (N.walk ω N.order).contrast (point u) (point v)
  let S := Real.exp (-(N.order.map N.length).sum)
  have hf : Integrable f μ := N.integrable_run μ N.order u u v v
  have hb (ω : Ω) : 2 / 3 * S * c ω ≤ f ω - 1 / 3 ∧ f ω ≤ 1 - 2 * S / 3 := by
    have h := (N.walk ω N.order).entrance_bounds u v
    rw [N.walk_cost] at h
    exact ⟨le_sub_iff_add_le'.mpr h.1, h.2.1⟩
  refine ⟨?_, ?_⟩
  · have hl : (∫ ω, 2 / 3 * S * c ω ∂μ) ≤ ∫ ω, f ω - 1 / 3 ∂μ :=
      integral_mono ((N.integrable_contrast μ u v).const_mul (2 / 3 * S))
        (hf.sub (integrable_const _)) (fun ω => (hb ω).1)
    rw [integral_const_mul, integral_sub hf (integrable_const _)] at hl
    simpa [S, f, c, N.matching_integral, le_sub_iff_add_le'] using hl
  · have hu := integral_mono hf (integrable_const (1 - 2 * S / 3))
      (fun ω => (hb ω).2)
    simpa [S, f, N.matching_integral] using hu

/-- `thm:entrance` The matching probability lies in the half-open interval from one third to one. -/
theorem matching_interval (u v : E) : 1 / 3 ≤ N.matching μ u v ∧ N.matching μ u v < 1 := by
  have hb := N.matching_bounds μ u v
  exact ⟨(le_add_of_nonneg_right (mul_nonneg (by positivity)
    (integral_nonneg fun ω => (N.walk ω N.order).contrast_nonneg _ _))).trans hb.1,
    hb.2.trans_lt (sub_lt_self _ (by positivity))⟩

/-- `thm:entrance` Uniformity is equivalent to balance at almost every locus. -/
theorem matching_criterion (u v : E) :
    N.matching μ u v = 1 / 3 ↔
      ∀ᵐ ω ∂μ, (N.walk ω N.order).Balanced (point u) (point v) := by
  let f := fun ω => (N.walk ω N.order).run u u v v
  have hp : 0 ≤ᵐ[μ] fun ω => f ω - 1 / 3 := by
    refine Filter.Eventually.of_forall fun ω => sub_nonneg.mpr ?_
    have h := (N.walk ω N.order).at_least_third (prob_point u) (prob_point v)
    rw [form_point] at h
    exact h
  have hi : Integrable f μ := N.integrable_run μ N.order u u v v
  have hz := integral_eq_zero_iff_of_nonneg_ae hp (hi.sub (integrable_const _))
  rw [integral_sub hi (integrable_const _), sub_eq_zero] at hz
  have hc : (∫ _ : Ω, (1 / 3 : ℝ) ∂μ) = 1 / 3 := by simp
  rw [hc] at hz
  rw [matching_integral]
  exact hz.trans (Filter.eventually_congr (Filter.Eventually.of_forall fun ω =>
    sub_eq_zero.trans ((N.walk ω N.order).entrance_bounds u v).2.2))

end Network

end RootBlob.Process
