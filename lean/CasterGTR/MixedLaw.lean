module

public import CasterGTR.Fit
public import CasterGTR.Population
import Caster.Foundations.SiteLawAux

/-!
# Empirical transition matrices for independent draws of a rate field

The law at an ordered pair is the mixture of its conditional laws given
the field. The same eigenbasis works for every conditional matrix, and
averaging preserves positivity of the eigenvalues.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Phylogenetics Wastral Caster Finset Filter Topology

namespace CasterGTR.Calibration.Mixed

variable {Ω X α : Type*} [MeasurableSpace Ω] [Fintype X] [DecidableEq X]
  [Fintype α] [DecidableEq α] (σ : SpeciesTree X) {ν : Measure Ω} {ρ : Ω → MSCRateField X}
  {π : α → ℝ} {Q : Matrix α α ℝ} {b : Module.Basis α ℝ (α → ℝ)} {f : α → ℝ}

/-- Conditional transition matrix for a pair of taxa, integrated over
the field and the waiting time to the gene MRCA. -/
def averageMatrix (ν : Measure Ω) (ρ : Ω → MSCRateField X) (Q : Matrix α α ℝ)
    (x y : X) : Matrix α α ℝ :=
  Matrix.of fun i j => ∫ ω, pathMatrix σ (ρ ω) Q x y i j ∂ν

variable (hρ : IsRateLaw ν ρ)
include hρ

private theorem joint_distance (x y : X) :
    Measurable fun p : Ω × ℝ => distance σ (ρ p.1) x y p.2 := by
  have hh (a : X) : Measurable fun p : Ω × ℝ =>
      height σ (ρ p.1) a (speciesHeight σ {x,y} + p.2) :=
    (measurable_intervalIntegral_prod (a := fun _ : ℝ => speciesHeight σ {a})
      (b := fun t => speciesHeight σ {x,y} + t)
      (g := fun ω t => ρ ω (mscBranchAt σ {a} t) t)
      measurable_const (measurable_const.add measurable_id)
      (measurable_rate_mscBranchAt σ {a} hρ.measurable)).comp measurable_swap
  exact (hh x).add (hh y)

private theorem matrix_integrable (hQ : IsRateMatrix Q) (x y : X) (i j : α) :
    Integrable (fun ω => pathMatrix σ (ρ ω) Q x y i j) ν := by
  have := hρ.probability
  have hm := measurable_transition_apply (Q := fun _ => Q) (joint_distance σ hρ x y)
    (fun _ _ => measurable_const) i j
  refine Integrable.of_bound
    (hm.stronglyMeasurable.integral_prod_right' (ν := expMeasure 1)).aestronglyMeasurable 1 ?_
  refine ae_of_all _ fun ω => ?_
  suffices h : ∀ᵐ t ∂expMeasure 1, ‖transition Q (distance σ (ρ ω) x y t) i j‖ ≤ 1 by
    simpa [pathMatrix] using norm_integral_le_of_norm_le_const h
  filter_upwards [ae_nonneg_expMeasure 1] with t ht
  have hp (w : α) : 0 ≤ transition Q (distance σ (ρ ω) x y t) i w :=
    Matrix.exp_smul_nonneg hQ.nonneg (distance_nonneg σ (individual hρ ω) x y ht) i w
  rw [Real.norm_eq_abs, abs_of_nonneg (hp j)]
  exact (single_le_sum (fun z _ => hp z) (mem_univ j)).trans_eq (cons_transition_row hQ _ _)

theorem average_decay_pos {k : ℝ} (hk : 0 ≤ k) (x y : X) :
    0 < ∫ ω, decay σ (ρ ω) k x y ∂ν := by
  have := hρ.probability
  have hm := (measurable_const (a := -k) |>.mul (joint_distance σ hρ x y)).exp
  have hi : Integrable (fun ω => decay σ (ρ ω) k x y) ν := by
    refine Integrable.of_bound
      (hm.stronglyMeasurable.integral_prod_right' (ν := expMeasure 1)).aestronglyMeasurable 1 ?_
    refine ae_of_all _ fun ω => ?_
    suffices h : ∀ᵐ t ∂expMeasure 1, ‖Real.exp (-k * distance σ (ρ ω) x y t)‖ ≤ 1 by
      simpa [decay] using norm_integral_le_of_norm_le_const h
    filter_upwards [ae_nonneg_expMeasure 1] with t ht
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk)
      (distance_nonneg σ (individual hρ ω) x y ht)
  have hp (ω : Ω) := decay_pos σ (individual hρ ω) hk x y
  have hs : Function.support (fun ω => decay σ (ρ ω) k x y) = Set.univ :=
    Set.eq_univ_of_forall fun ω => (hp ω).ne'
  exact (integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun ω => (hp ω).le) hi).mpr (by simp [hs])

theorem average_row (hQ : IsRateMatrix Q) (x y : X) (i : α) :
    (∑ j, averageMatrix σ ν ρ Q x y i j) = 1 := by
  have := hρ.probability
  simp only [averageMatrix, Matrix.of_apply]
  rw [← integral_finsetSum _ (fun j _ => matrix_integrable σ hρ hQ x y i j)]
  have h (ω : Ω) := path_row σ (individual hρ ω) hQ x y i
  simp [h]

/-- The eigenvalues of the limiting conditional matrices. Paper `lem:matrix`. -/
theorem average_scales (hQ : IsRateMatrix Q)
    (hm : ∀ i, Repeated.Mode Q (f i) (b i)) (x y : X) :
    scales b (averageMatrix σ ν ρ Q x y) (fun i => ∫ ω, decay σ (ρ ω) (f i) x y ∂ν) := by
  intro k
  funext i
  simp only [Matrix.mulVec, dotProduct, averageMatrix, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [← integral_mul_const]
  rw [← integral_finsetSum _ (fun j _ => (matrix_integrable σ hρ hQ x y i j).mul_const (b k j))]
  exact integral_congr_ae (ae_of_all _ fun ω =>
    congrFun (path_scales σ (individual hρ ω) hQ hm x y k) i)

theorem average_unit (hQ : IsRateMatrix Q)
    (hm : ∀ i, Repeated.Mode Q (f i) (b i)) (x y : X) :
    IsUnit (averageMatrix σ ν ρ Q x y).det :=
  scales_unit (average_scales σ hρ hQ hm x y)
    (fun i => average_decay_pos σ hρ (decay_nonneg hQ hm i) x y)

variable [MeasurableSpace α] [MeasurableSingletonClass α]

omit hρ [DecidableEq X] in
private theorem measurable_event (x y : X) (i j : α) :
    Measurable fun z : (MSCSources X × Ω) × (X → α) => event i j (z.2 x) (z.2 y) :=
  (measurable_of_countable (fun w : X → α => event i j (w x) (w y))).comp measurable_snd

private theorem event_integral (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1)
    (hQ : IsRateMatrix Q) (hrev : IsReversible π Q) (x y : X) (i j : α) :
    (∫ z, event i j (z.2 x) (z.2 y) ∂Repeated.geneLaw σ ν ρ π Q) =
      ∫ ω, ∫ s, ∑ w, siteMass σ ρ (fun _ => π) (fun _ => Q) (s,ω) w *
        event i j (w x) (w y) ∂mscSourcesLaw X ∂ν := by
  have := hρ.probability
  have hm := siteMass_measurable (π := fun _ => π) (Q := fun _ => Q) σ hρ
    (fun _ => measurable_const) (fun _ _ => measurable_const)
  have hp := siteMass_prob (π := fun _ => π) (Q := fun _ => Q) σ hρ
    (fun _ => hπ) (fun _ => hn) (fun _ => hQ) (fun _ => hrev)
  have he (u v : α) : |event i j u v| ≤ 1 := by
    unfold event
    split <;> simp
  refine (cons_integral_bind_pattern hm (hp.mono fun _ h => h.1) (hp.mono fun _ h => h.2)
    (measurable_event x y i j) (C := 1) (fun z => he _ _)).trans (integral_prod_symm _ ?_)
  have hs : Measurable fun p => ∑ w, siteMass σ ρ (fun _ => π) (fun _ => Q) p w *
      event i j (w x) (w y) :=
    Finset.measurable_sum _ fun w _ => (hm w).mul measurable_const
  refine Integrable.of_bound hs.aestronglyMeasurable 1 ?_
  filter_upwards [hp] with p hp'
  rw [Real.norm_eq_abs]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ hp'.2.le)
  refine sum_le_sum fun w _ => ?_
  rw [abs_mul, abs_of_nonneg (hp'.1 w)]
  exact mul_le_of_le_one_right (hp'.1 w) (he _ _)

/-- Conditioning on the drawn field leaves a stationary process with
the same rate matrix. -/
theorem event_mean (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1)
    (hQ : IsRateMatrix Q) (hrev : IsReversible π Q)
    {x y : X} (hxy : x ≠ y) (i j : α) :
    (∫ z, event i j (z.2 x) (z.2 y) ∂Repeated.geneLaw σ ν ρ π Q) =
      π i * averageMatrix σ ν ρ Q x y i j := by
  rw [event_integral σ hρ hπ hn hQ hrev]
  simp only [averageMatrix, Matrix.of_apply]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  dsimp only
  rw [← Calibration.event_mean σ (individual hρ ω) hπ hn hQ hrev hxy i j, law,
    event_integral σ (individual hρ ω) hπ hn hQ hrev, integral_dirac]
  rfl

theorem empirical_limit (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1)
    (hQ : IsRateMatrix Q) (hrev : IsReversible π Q)
    {x y : X} (hxy : x ≠ y) (i j : α) :
    ∀ᵐ z ∂Measure.infinitePi (fun _ : ℕ => Repeated.geneLaw σ ν ρ π Q),
      Tendsto (fun n => empirical (fun k => (z k).2) n x y i j) atTop
        (𝓝 (π i * averageMatrix σ ν ρ Q x y i j)) := by
  have := Repeated.geneLaw_probability (σ := σ) hρ hπ hn hQ hrev
  rw [← event_mean σ hρ hπ hn hQ hrev hxy]
  have hm := measurable_event (Ω := Ω) x y i j
  apply iid_average hm
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun z => ?_)
  simp only [event]
  split <;> simp

/-- Paper `lem:matrix`. -/
theorem observed_limit (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1)
    (hQ : IsRateMatrix Q) (hrev : IsReversible π Q) :
    ∀ᵐ z ∂Measure.infinitePi (fun _ : ℕ => Repeated.geneLaw σ ν ρ π Q), ∀ x y, x ≠ y → ∀ i j,
      Tendsto (fun n => observed (fun k => (z k).2) n x y i j) atTop
        (𝓝 (averageMatrix σ ν ρ Q x y i j)) := by
  refine ae_all_iff.mpr fun x => ae_all_iff.mpr fun y => ?_
  by_cases hxy : x = y
  · exact ae_of_all _ fun _ h => (h hxy).elim
  have hl := empirical_limit σ hρ hπ hn hQ hrev hxy
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hl i)] with z hz
  intro _ i j
  have hd := tendsto_finsetSum univ (fun u _ => hz i u)
  rw [← mul_sum, average_row σ hρ hQ, mul_one] at hd
  have he := (hz i j).div hd (hπ i).ne'
  rw [mul_div_cancel_left₀ _ (hπ i).ne'] at he
  exact he

/-- The fitted score has the matrix ratio limit even when the rate
fields at different loci are independent draws from the same law. Paper `lem:matrix`. -/
theorem fitted_limit (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1)
    (hQ : IsRateMatrix Q) (hrev : IsReversible π Q) (r : X) (q : QuartetTree X) :
    ∀ᵐ z ∂Measure.infinitePi (fun _ : ℕ => Repeated.geneLaw σ ν ρ π Q),
      Tendsto (fun n => (∑ i ∈ range n,
        score (site (fun k => (z k).2) n r (z i).2) q) / n) atTop
          (𝓝 (score (value (averageMatrix σ ν ρ Q) r) q)) := by
  obtain ⟨b,f,hm⟩ := eigenbasis hπ hrev
  filter_upwards [observed_limit σ hρ hπ hn hQ hrev] with z hz
  change Tendsto (fun n => (∑ i ∈ range n, score (site (fun k => (z k).2) n r
    ((fun k => (z k).2) i)) q) / n) _ _
  have he (n : ℕ) := score_average (fun k => (z k).2) n r q
  simp_rw [he]
  refine score_limit (fun x y => ?_) q
  by_cases h : x = r ∨ y = r ∨ x = y
  · simp [value, h]
  simp only [value, h, ↓reduceIte]
  push Not at h
  exact ratio_tendsto (hz x r h.1) (hz x y h.2.2) (hz y r h.2.1)
    (average_unit σ hρ hQ hm x r) (average_unit σ hρ hQ hm y r)

end CasterGTR.Calibration.Mixed
