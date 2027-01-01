module

public import CasterGTR.Pair
public import CasterGTR.FullTree
public import CasterGTR.Sampling

/-!
# Consistency of the paired score with arbitrary positive frequencies

The weight of a rare match can be large. The first moment of every quartet score
is bounded by the alphabet size, so the strong law still applies. The coalescent
comparison for bounded scores extends by positive reweighting and dominated convergence.
-/

@[expose] public noncomputable section

open Finset Phylogenetics Caster Wastral MeasureTheory Filter Topology
open scoped ENNReal

namespace CasterGTR

private theorem integrable_pattern {E β : Type*} [MeasurableSpace E] [Fintype β]
    [MeasurableSpace β] [MeasurableSingletonClass β] {μ : Measure E} [IsProbabilityMeasure μ]
    {P : E → β → ℝ} (hP : ∀ x, Measurable fun p => P p x) (hP0 : ∀ᵐ p ∂μ, ∀ x, 0 ≤ P p x)
    {f : E × β → ℝ} (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) {C : ℝ}
    (hC : ∀ᵐ p ∂μ, ∑ x, P p x * f (p, x) ≤ C) :
    Integrable f (μ.bind fun p => (Measure.dirac p).prod (patternMeasure (P p))) := by
  refine ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hf0)).2 ?_⟩
  have hκ : Measurable (fun p => (Measure.dirac p).prod (patternMeasure (P p))) :=
    measurable_dirac_prod_sum_dirac hP
  rw [Measure.lintegral_bind hκ.aemeasurable hf.ennreal_ofReal.aemeasurable]
  refine lt_of_le_of_lt (lintegral_mono_ae (g := fun _ => ENNReal.ofReal C) ?_) ?_
  · filter_upwards [hP0, hC] with p hp hc
    have : IsFiniteMeasure (patternMeasure (P p)) := isFiniteMeasure_sum_dirac _
    rw [Measure.dirac_prod, lintegral_map hf.ennreal_ofReal measurable_prodMk_left]
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal hc)
    simp only [patternMeasure, lintegral_finsetSum_measure, lintegral_smul_measure,
      lintegral_dirac, smul_eq_mul]
    rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg (hp x) (hf0 _))]
    exact le_of_eq (sum_congr rfl fun x _ => (ENNReal.ofReal_mul (hp x)).symm)
  · simp

variable {X α Ω : Type*} [Fintype X] [DecidableEq X] [Fintype α] [DecidableEq α]
  [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSingletonClass α]
  {σ : SpeciesTree X} {ν : Measure Ω} {ρ : Ω → MSCRateField X}
  {π : Ω → α → ℝ} {Q : Ω → Matrix α α ℝ}

/-- A quartet's score is integrable without a common lower bound on the frequencies. Paper `lem:pair`. -/
theorem pair_integrable (σ : SpeciesTree X) (hρ : IsRateLaw ν ρ)
    (hπ : ∀ ω i, 0 < π ω i) (hnorm : ∀ ω, ∑ i, π ω i = 1)
    (hQ : ∀ ω, IsRateMatrix (Q ω)) (hrev : ∀ ω, IsReversible (π ω) (Q ω))
    (hπm : ∀ i, Measurable fun ω => π ω i) (hQm : ∀ i j, Measurable fun ω => Q ω i j)
    (q : QuartetTree X) :
    Integrable (fun z => quartetWeight (matchWeight (π z.1.2)) q z.2) (pairLaw σ ν ρ π Q) := by
  have := hρ.probability
  refine integrable_pattern (pairMass_measurable σ hρ hπm hQm)
    ((pairMass_prob σ hρ hπ hnorm hQ hrev).mono fun _ hp => hp.1)
    (measurable_quartetWeight (w := fun ω => matchWeight (π ω)) (matchWeight_measurable hπm) q)
    ?_ (C := Fintype.card α) ?_
  · intro z
    unfold Caster.quartetWeight
    refine mul_nonneg (by norm_num) (sum_nonneg fun ij _ => ?_)
    split
    · exact matchWeight_nonneg (hπ z.1.2) _ _ _ _
    · exact le_rfl
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (cons_ae_mscGeneTree σ)] with p hp
    exact tree_weight_bound (hπ p.2) (hQ p.2) (hrev p.2) hp.1
      (hp.2 (ρ p.2) fun D t => (hρ.pos p.2 D t).le) q

/-- A strict mean gap under all bounded positive reweightings of the score
persists for the integrable score. Reserve a positive bounded fraction and
approximate the rest from below. -/
private theorem remove_floor {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {p : E → Ω} (hp : Measurable p) {f : E → ℝ} (hf : Integrable f μ)
    {B : Ω → ℝ} (hB : Measurable B) (h0 : ∀ ω, 0 ≤ B ω)
    (hgap : ∀ c : Ω → ℝ, Measurable c → (∀ ω, 0 < c ω) → ∀ M : ℝ, (∀ ω, c ω * B ω ≤ M) →
      0 < ∫ z, c (p z) * f z ∂μ) :
    0 < ∫ z, f z ∂μ := by
  let a := fun ω => 1 / (2 + B ω)
  let b := fun (n : ℕ) ω => if B ω ≤ n then 1 - a ω else a ω
  have ha : Measurable a := measurable_const.div (measurable_const.add hB)
  have hap (ω : Ω) : 0 < a ω := by
    have := h0 ω
    unfold a
    positivity
  have hal (ω : Ω) : a ω < 1 := by
    unfold a
    rw [div_lt_iff₀ (by linarith [h0 ω] : 0 < 2 + B ω)]
    linarith [h0 ω]
  have hab (ω : Ω) : a ω * B ω ≤ 1 := by
    unfold a
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith [h0 ω] : 0 < 2 + B ω)]
    linarith
  have hb (n : ℕ) : Measurable (b n) :=
    Measurable.ite (measurableSet_le hB measurable_const) (measurable_const.sub ha) ha
  have hbp (n : ℕ) (ω : Ω) : 0 < b n ω := by
    unfold b
    split
    · exact sub_pos.mpr (hal ω)
    · exact hap ω
  have hbl (n : ℕ) (ω : Ω) : b n ω ≤ 1 := by
    unfold b
    split
    · exact sub_le_self _ (hap ω).le
    · exact (hal ω).le
  have hbb (n : ℕ) (ω : Ω) : b n ω * B ω ≤ n + 1 := by
    by_cases h : B ω ≤ n
    · exact (mul_le_of_le_one_left (h0 ω) (hbl n ω)).trans (by linarith)
    · rw [show b n ω = a ω from ite_eq_right h]
      exact (hab ω).trans (by simp)
  have hlim : Tendsto (fun n => ∫ z, b n (p z) * f z ∂μ) atTop
      (𝓝 (∫ z, (1 - a (p z)) * f z ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖f z‖)
      (fun n => (((hb n).comp hp).aestronglyMeasurable.mul hf.aestronglyMeasurable))
      hf.norm ?_ ?_
    · intro n
      refine ae_of_all μ fun z => ?_
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (hbp n _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hbl n _)
    · refine ae_of_all μ fun z => ?_
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (B (p z)))]
        with n hn
      simp [b, hn]
  have hrest := ge_of_tendsto' hlim (fun n => (hgap (b n) (hb n) (hbp n) _ (hbb n)).le)
  have hi : Integrable (fun z => a (p z) * f z) μ := by
    refine hf.mono ((ha.comp hp).aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
    refine ae_of_all μ fun z => ?_
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (hap _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hal _).le
  simp only [sub_mul, one_mul] at hrest
  rw [integral_sub hf hi] at hrest
  exact (hgap a ha hap 1 hab).trans_le (sub_nonneg.mp hrest)

private theorem scale_quartetWeight {β : Type*} (w : β → β → β → β → ℝ)
    (q : QuartetTree X) (m : X → β) (c : ℝ) :
    quartetWeight (fun a b d e => c * w a b d e) q m = c * quartetWeight w q m := by
  unfold Caster.quartetWeight
  rw [mul_left_comm c, mul_sum _ _ c]
  congr 1
  apply sum_congr rfl
  intro i _
  split <;> simp

private theorem scale_gap {β : Type*} [Fintype β]
    {L : ℝ → ℝ → ℝ → ℝ → ℝ → β → β → β → β → ℝ}
    {w : β → β → β → β → ℝ} {F : ℝ → ℝ → ℝ} (h : cons_HasGap L w F) (c : ℝ) :
    cons_HasGap L (fun a b d e => c * w a b d e) (fun s t => c * F s t) := by
  intro a b d e x
  have hm (v : β → β → β → β → ℝ) :
      cons_quartetMean L a b d e x (fun i j k l => c * v i j k l) =
        c * cons_quartetMean L a b d e x v := by
    simp only [cons_quartetMean, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [hm w, show toACBD (fun i j k l => c * w i j k l) =
    (fun i j k l => c * toACBD w i j k l) by rfl, hm (toACBD w),
    show toADBC (fun i j k l => c * w i j k l) =
    (fun i j k l => c * toADBC w i j k l) by rfl, hm (toADBC w), ← mul_sub,
    (h a b d e x).1, (h a b d e x).2]
  exact ⟨rfl, rfl⟩

/-- Strict preference of the full-tree match score for every species quartet.
The generator and equilibrium frequencies can both vary between loci. -/
theorem pairFullGap_unbounded (hσ : σ.IsBinary) (hρ : IsRateLaw ν ρ)
    (hπ : ∀ ω i, 0 < π ω i) (hnorm : ∀ ω, ∑ i, π ω i = 1)
    (hQ : ∀ ω, IsRateMatrix (Q ω)) (hrev : ∀ ω, IsReversible (π ω) (Q ω))
    (hn : ∀ ω, ∃ i j, i ≠ j ∧ 0 < Q ω i j)
    (hπm : ∀ i, Measurable fun ω => π ω i) (hQm : ∀ i j, Measurable fun ω => Q ω i j)
    {q r : QuartetTree X} (hq : Displays (unroot σ.clusters) q) (hr : r ∈ q.alternatives) :
    ∫ z, quartetWeight (matchWeight (π z.1.2)) r z.2 ∂pairLaw σ ν ρ π Q <
      ∫ z, quartetWeight (matchWeight (π z.1.2)) q z.2 ∂pairLaw σ ν ρ π Q := by
  have := pairLaw_probability (σ := σ) hρ hπ hnorm hQ hrev hπm hQm
  have hint := pair_integrable σ hρ hπ hnorm hQ hrev hπm hQm
  rw [← sub_pos, ← integral_sub (hint q) (hint r)]
  let W := fun ω => matchWeight (π ω)
  let A := fun ω (p : (α × α) × (α × α) × (α × α) × (α × α)) =>
    |W ω p.1 p.2.1 p.2.2.1 p.2.2.2|
  let B := fun ω => ∑ p, A ω p
  have hBm : Measurable B := Finset.measurable_sum _ fun p _ =>
    (matchWeight_measurable hπm p.1 p.2.1 p.2.2.1 p.2.2.2).abs
  have hB (ω : Ω) (a b c d : α × α) : |W ω a b c d| ≤ B ω :=
    single_le_sum (f := A ω) (fun _ _ => abs_nonneg _) (mem_univ (a,b,c,d))
  refine remove_floor (p := fun z => z.1.2) (measurable_snd.comp measurable_fst)
    ((hint q).sub (hint r)) hBm (fun ω => sum_nonneg fun _ _ => abs_nonneg _) ?_
  intro c hc hc0 M hM
  let V := fun ω a b d e => c ω * W ω a b d e
  have hVm : ∀ a b d e, Measurable fun ω => V ω a b d e :=
    fun a b d e => hc.mul (matchWeight_measurable hπm a b d e)
  have hVs : ∀ ω, IsQuartetSymmetric (V ω) := by
    intro ω
    obtain ⟨h₁,h₂,h₃⟩ := matchWeight_symmetric (π ω)
    exact ⟨fun _ _ _ _ => congrArg (c ω * ·) (h₁ _ _ _ _),
      fun _ _ _ _ => congrArg (c ω * ·) (h₂ _ _ _ _),
      fun _ _ _ _ => congrArg (c ω * ·) (h₃ _ _ _ _)⟩
  have hVb (ω : Ω) (a b d e : α × α) : |V ω a b d e| ≤ M := by
    unfold V
    rw [abs_mul, abs_of_pos (hc0 ω)]
    exact (mul_le_mul_of_nonneg_left (hB ω a b d e) (hc0 ω).le).trans (hM ω)
  have key := pairFullGap (w := V) (F := fun ω L x => c ω * traceGap (Q ω) L x)
    hσ hρ hπ hnorm hQ hrev hπm hQm hVm hVs
    (fun ω => scale_gap (pair_hasGap (hπ ω) (hQ ω) (hrev ω)) (c ω))
    (fun ω L => by simp [traceGap_zero]) (fun ω L x hx =>
      mul_pos (hc0 ω) (traceGap_pos (hπ ω) (hQ ω) (hrev ω) (hn ω) L x hx)) hVb hq hr
  have hVi (u : QuartetTree X) :
      Integrable (fun z => quartetWeight (V z.1.2) u z.2) (pairLaw σ ν ρ π Q) := by
    refine Integrable.of_bound (measurable_quartetWeight hVm u).aestronglyMeasurable
      (Fintype.card (X × X × X × X) * max M 0) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs]
    exact abs_quartetWeight_le (le_max_right _ _)
      (fun _ _ _ _ => (hVb _ _ _ _ _).trans (le_max_left _ _)) _ _
  rw [← sub_pos, ← integral_sub (hVi q) (hVi r)] at key
  simpa only [V, W, scale_quartetWeight, mul_sub, Pi.sub_apply] using key

/-- Strong consistency of the additive match score for an arbitrary finite
alphabet and nonzero reversible generators. The observations are i.i.d. loci. Paper `thm:main`. -/
theorem pair_consistent (hσ : σ.IsBinary) (hρ : IsRateLaw ν ρ)
    (hπ : ∀ ω i, 0 < π ω i) (hnorm : ∀ ω, ∑ i, π ω i = 1)
    (hQ : ∀ ω, IsRateMatrix (Q ω)) (hrev : ∀ ω, IsReversible (π ω) (Q ω))
    (hn : ∀ ω, ∃ i j, i ≠ j ∧ 0 < Q ω i j)
    (hπm : ∀ i, Measurable fun ω => π ω i) (hQm : ∀ i j, Measurable fun ω => Q ω i j) :
    ∀ᵐ g ∂Measure.infinitePi (fun _ : ℕ => pairLaw σ ν ρ π Q), ∀ᶠ n in atTop,
      IsUniqueMax (fun T => ∑ i ∈ range n, quartetSupport
        (fun q => quartetWeight (matchWeight (π (g i).1.2)) q (g i).2) T)
        (unroot σ.clusters) := by
  have := pairLaw_probability (σ := σ) hρ hπ hnorm hQ hrev hπm hQm
  exact iid_consistency (μ := pairLaw σ ν ρ π Q)
    (w := fun z q => quartetWeight (matchWeight (π z.1.2)) q z.2) hσ
    (measurable_quartetWeight (w := fun ω => matchWeight (π ω)) (matchWeight_measurable hπm))
    (pair_integrable σ hρ hπ hnorm hQ hrev hπm hQm)
    (fun _ _ => pairFullGap_unbounded hσ hρ hπ hnorm hQ hrev hn hπm hQm)

end CasterGTR
