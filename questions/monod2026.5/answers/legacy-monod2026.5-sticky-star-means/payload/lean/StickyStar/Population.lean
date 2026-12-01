import StickyStar.Orbit

/-! The probability bridge uses actual coordinate relabeling, its measurable
inverse, and a finite second moment. No objective-average or coercivity
identity is supplied as a hypothesis. -/
namespace StickyStar

open MeasureTheory Finset

variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]

theorem oscillation_zero : oscillation (fun _ _ : X => 0) = 0 :=
  (oscillation_zero_iff _).mpr ⟨0, fun _ _ _ => rfl⟩

theorem distance_le_ranges (v u : Array X) :
    distance v u ≤ oscillation v + oscillation u := by
  obtain ⟨e, he⟩ := fmax_attained (fun e : Edge X => v e.1.1 e.1.2-u e.1.1 e.1.2)
  obtain ⟨f, hf⟩ := fmin_attained (fun e : Edge X => v e.1.1 e.1.2-u e.1.1 e.1.2)
  have hv := difference_le_oscillation v e.2 f.2
  have hu := difference_le_oscillation u f.2 e.2
  change fmax (fun e : Edge X => v e.1.1 e.1.2-u e.1.1 e.1.2) -
    fmin (fun e : Edge X => v e.1.1 e.1.2-u e.1.1 e.1.2) ≤
      oscillation v + oscillation u
  rw [he,hf]
  linarith

theorem range_le_distance_add (v u : Array X) :
    oscillation v ≤ distance v u + oscillation u := by
  obtain ⟨e, he⟩ := fmax_attained (fun e : Edge X => v e.1.1 e.1.2)
  obtain ⟨f, hf⟩ := fmin_attained (fun e : Edge X => v e.1.1 e.1.2)
  have hd := difference_le_oscillation (fun a b => v a b-u a b) e.2 f.2
  have hu := difference_le_oscillation u e.2 f.2
  change _ ≤ distance v u at hd
  change fmax (fun e : Edge X => v e.1.1 e.1.2) -
    fmin (fun e : Edge X => v e.1.1 e.1.2) ≤ distance v u + oscillation u
  rw [he,hf]
  linarith

theorem distance_from_star (u : Array X) :
    distance (fun _ _ => 0) u = oscillation u := by
  have hupper := distance_le_ranges (fun _ _ => 0) u
  rw [oscillation_zero,zero_add] at hupper
  obtain ⟨e, he⟩ := fmax_attained (fun e : Edge X => u e.1.1 e.1.2)
  obtain ⟨f, hf⟩ := fmin_attained (fun e : Edge X => u e.1.1 e.1.2)
  have hlower := difference_le_oscillation (fun a b => (0 : ℝ)-u a b) f.2 e.2
  change _ ≤ distance (fun _ _ => 0) u at hlower
  apply le_antisymm hupper
  unfold oscillation
  rw [he,hf]
  linarith

theorem distance_star_input (v u : Array X) (hu : oscillation u = 0) :
    distance v u = oscillation v := by
  have hupper := distance_le_ranges v u
  have hlower := range_le_distance_add v u
  rw [hu,add_zero] at hupper hlower
  exact le_antisymm hupper hlower

theorem oscillation_measurable : Measurable (fun u : Array X => oscillation u) := by
  have hcoord : ∀ e : Edge X, Measurable (fun u : Array X => u e.1.1 e.1.2) :=
    fun e => (measurable_pi_apply e.1.2).comp (measurable_pi_apply e.1.1)
  have measurable_fmax (f : Edge X → Array X → ℝ) (hf : ∀ e, Measurable (f e)) :
      Measurable (fun u => fmax (fun e => f e u)) := by
    convert Finset.measurable_sup' Finset.univ_nonempty (fun e _ => hf e) using 1
    funext u
    simp only [fmax, Finset.sup'_apply]
  have hmax := measurable_fmax _ hcoord
  have hmin : Measurable (fun u : Array X =>
      fmin (fun e : Edge X => u e.1.1 e.1.2)) := by
    have hneg := (measurable_fmax (fun e u => -u e.1.1 e.1.2) (fun e => (hcoord e).neg)).neg
    convert hneg using 1
    funext u
    let coord (e : Edge X) : ℝ := u e.1.1 e.1.2
    change fmin coord = -fmax (fun e => -coord e)
    obtain ⟨i, hi⟩ := fmin_attained coord
    obtain ⟨j, hj⟩ := fmax_attained (fun e => -coord e)
    have h₁ := fmin_le coord j
    have h₂ := le_fmax (fun e => -coord e) i
    rw [hi] at h₁
    rw [hj] at h₂
    rw [hi, hj]
    linarith only [h₁, h₂]
  exact hmax.sub hmin

theorem distance_measurable (v : Array X) :
    Measurable (fun u : Array X => distance v u) := by
  apply oscillation_measurable.comp
  apply Measurable.of_eval
  intro a
  apply Measurable.of_eval
  intro b
  exact measurable_const.sub ((measurable_pi_apply b).comp (measurable_pi_apply a))

private def relabelMeasurableEquiv (σ : Equiv.Perm X) : Array X ≃ᵐ Array X where
  toFun := relabel σ
  invFun := relabel σ.symm
  left_inv u := by ext a b; simp [relabel]
  right_inv u := by ext a b; simp [relabel]
  measurable_toFun := by
    apply Measurable.of_eval
    intro a
    apply Measurable.of_eval
    intro b
    exact (measurable_pi_apply (σ.symm b)).comp (measurable_pi_apply (σ.symm a))
  measurable_invFun := by
    apply Measurable.of_eval
    intro a
    apply Measurable.of_eval
    intro b
    exact (measurable_pi_apply (σ b)).comp (measurable_pi_apply (σ a))

theorem range_integrable (μ : Measure (Array X)) [IsFiniteMeasure μ]
    (hsecond : Integrable (fun u : Array X => (oscillation u)^2) μ) :
    Integrable (fun u : Array X => oscillation u) μ := by
  apply ((integrable_const (1 : ℝ)).add hsecond).mono'
    oscillation_measurable.aestronglyMeasurable
  filter_upwards [] with u
  rw [Real.norm_eq_abs, abs_of_nonneg (oscillation_nonneg u)]
  change oscillation u ≤ 1 + (oscillation u)^2
  nlinarith [sq_nonneg (oscillation u - 1 / 2)]

theorem squared_distance_integrable (μ : Measure (Array X)) [IsFiniteMeasure μ]
    (hsecond : Integrable (fun u : Array X => (oscillation u)^2) μ)
    (v : Array X) : Integrable (fun u : Array X => (distance v u)^2) μ := by
  apply ((integrable_const (2*(oscillation v)^2)).add (hsecond.const_mul 2)).mono'
    ((distance_measurable v).pow_const 2).aestronglyMeasurable
  filter_upwards [] with u
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have hd := oscillation_nonneg (fun a b => v a b-u a b)
  have hv := oscillation_nonneg v
  have hu := oscillation_nonneg u
  have hbound := distance_le_ranges v u
  change 0 ≤ distance v u at hd
  have hsquare := mul_le_mul hbound hbound hd (add_nonneg hv hu)
  change (distance v u)^2 ≤ 2 * (oscillation v)^2 + 2 * (oscillation u)^2
  nlinarith [sq_nonneg (oscillation v - oscillation u)]

theorem orbit_integrable (μ : Measure (Array X)) (hex : Exchangeable μ)
    (v : Array X) (hv : Integrable (fun u : Array X => (distance v u)^2) μ) :
    Integrable (fun u => orbitObjective u v) μ := by
  apply Integrable.div_const
  exact integrable_finsetSum _ (fun σ _ => (hex σ).integrable_comp_of_integrable hv)

/-- The finite relabeling average is proved equal to the actual population
objective from measure preservation and a measurable inverse. -/
theorem population_orbit_average (μ : Measure (Array X)) (hex : Exchangeable μ)
    (v : Array X) (hv : Integrable (fun u : Array X => (distance v u)^2) μ) :
    (∫ u, orbitObjective u v ∂μ) = populationObjective μ v := by
  classical
  unfold orbitObjective
  rw [integral_div, integral_finsetSum
    (f := fun σ u => (distance v (relabel σ u))^2) Finset.univ
    (fun σ _ => (hex σ).integrable_comp_of_integrable hv)]
  have hcomp : ∀ σ : Equiv.Perm X,
      (∫ u, (distance v (relabel σ u))^2 ∂μ) = populationObjective μ v := by
    intro σ
    exact (hex σ).integral_comp (relabelMeasurableEquiv σ).measurableEmbedding
      (fun u => (distance v u)^2)
  simp_rw [hcomp]
  have hP : (Fintype.card (Equiv.Perm X) : ℝ) ≠ 0 := by positivity
  simp [hP]

theorem population_baseline (μ : Measure (Array X)) :
    populationObjective μ (fun _ _ => 0) = ∫ u, (oscillation u)^2 ∂μ := by
  simp only [populationObjective,distance_from_star]

/-- Every exchangeable ultrametric law with a finite second moment has
the global star gap; the conclusion holds for every symmetric ambient
candidate, without an ultrametric constraint on that candidate. -/
theorem population_gap [Nonempty (Frame X)]
    (μ : Measure (Array X)) [IsProbabilityMeasure μ]
    (hex : Exchangeable μ) (hu : ∀ᵐ u ∂μ, Ultrametric u)
    (hsecond : Integrable (fun u : Array X => (oscillation u)^2) μ)
    (v : Array X) (hv : Symmetric v) :
    populationObjective μ (fun _ _ => 0) +
      meanRange μ / (3 * (Fintype.card (Frame X) : ℝ)) * oscillation v ≤
        populationObjective μ v := by
  have hr := range_integrable μ hsecond
  have hc := squared_distance_integrable μ hsecond v
  have hleft : Integrable (fun u : Array X => (oscillation u)^2 +
      oscillation u / (3 * (Fintype.card (Frame X) : ℝ)) * oscillation v) μ :=
    hsecond.add ((hr.div_const _).mul_const _)
  have hle := integral_mono_ae hleft (orbit_integrable μ hex v hc)
    (hu.mono (fun u huu => orbit_gap u v huu hv))
  rw [integral_add hsecond ((hr.div_const _).mul_const _),
    integral_mul_const,integral_div,population_orbit_average μ hex v hc] at hle
  simpa only [population_baseline,meanRange] using hle

theorem meanRange_nonneg (μ : Measure (Array X)) : 0 ≤ meanRange μ :=
  integral_nonneg oscillation_nonneg

theorem meanRange_positive_iff (μ : Measure (Array X)) [IsFiniteMeasure μ]
    (hsecond : Integrable (fun u : Array X => (oscillation u)^2) μ) :
    0 < meanRange μ ↔ 0 < μ {u : Array X | 0 < oscillation u} := by
  have hsupport : Function.support (fun u : Array X => oscillation u) =
      {u : Array X | 0 < oscillation u} := by
    ext u
    simp only [Function.mem_support,Set.mem_setOf_eq]
    constructor
    · intro hne
      exact lt_of_le_of_ne (oscillation_nonneg u) (Ne.symm hne)
    · intro hp
      exact ne_of_gt hp
  simpa only [meanRange,hsupport] using
    integral_pos_iff_support_of_nonneg oscillation_nonneg (range_integrable μ hsecond)

theorem population_star_law (μ : Measure (Array X)) [IsProbabilityMeasure μ]
    (hstar : ∀ᵐ u ∂μ, oscillation u = 0) (v : Array X) :
    populationObjective μ v = (oscillation v)^2 := by
  unfold populationObjective
  calc
    (∫ u, (distance v u)^2 ∂μ) = ∫ _ : Array X, (oscillation v)^2 ∂μ :=
      integral_congr_ae (hstar.mono fun u huu =>
        congrArg (fun x : ℝ => x^2) (distance_star_input v u huu))
    _ = _ := by simp

theorem population_unique_star [Nonempty (Frame X)]
    (μ : Measure (Array X)) [IsProbabilityMeasure μ]
    (hex : Exchangeable μ) (hu : ∀ᵐ u ∂μ, Ultrametric u)
    (hsecond : Integrable (fun u : Array X => (oscillation u)^2) μ)
    (v : Array X) (hv : Symmetric v)
    (hmin : populationObjective μ v ≤ populationObjective μ (fun _ _ => 0)) :
    ∃ c : ℝ, ∀ a b, a ≠ b → v a b = c := by
  apply (oscillation_zero_iff v).mp
  have hn := oscillation_nonneg v
  by_cases hz : meanRange μ = 0
  · have hae : ∀ᵐ u ∂μ, oscillation u = 0 :=
      (integral_eq_zero_iff_of_nonneg oscillation_nonneg
        (range_integrable μ hsecond)).mp hz
    rw [population_star_law μ hae v,population_star_law μ hae (fun _ _ => 0),
      oscillation_zero] at hmin
    nlinarith
  · have hp : 0 < meanRange μ := lt_of_le_of_ne (meanRange_nonneg μ) (Ne.symm hz)
    have hcoef : 0 < meanRange μ / (3 * (Fintype.card (Frame X) : ℝ)) :=
      div_pos hp (by positivity)
    have hgap := population_gap μ hex hu hsecond v hv
    by_contra hvzero
    have hpos : 0 < oscillation v := lt_of_le_of_ne hn (Ne.symm hvzero)
    have hh := mul_pos hcoef hpos
    linarith

theorem population_approximate_bound [Nonempty (Frame X)]
    (μ : Measure (Array X)) [IsProbabilityMeasure μ]
    (hex : Exchangeable μ) (hu : ∀ᵐ u ∂μ, Ultrametric u)
    (hsecond : Integrable (fun u : Array X => (oscillation u)^2) μ)
    (hpositive : 0 < meanRange μ) (v : Array X) (hv : Symmetric v)
    (ε : ℝ) (happrox : populationObjective μ v ≤
      populationObjective μ (fun _ _ => 0) + ε) :
    oscillation v ≤ ε / (meanRange μ / (3 * (Fintype.card (Frame X) : ℝ))) := by
  have hcoef : 0 < meanRange μ / (3 * (Fintype.card (Frame X) : ℝ)) :=
    div_pos hpositive (by positivity)
  apply (le_div_iff₀ hcoef).mpr
  have hgap := population_gap μ hex hu hsecond v hv
  nlinarith

end StickyStar
