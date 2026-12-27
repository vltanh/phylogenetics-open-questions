module

public import CalibratedDates.DataDefs
public import CalibratedDates.Separation
public import CalibratedDates.Dates
public import CalibratedDates.Consistency

@[expose] public section

open Filter Finset
open scoped BigOperators Classical Topology
noncomputable section

namespace CalibratedDates

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
variable {P : Measure (PairIndex → ℝ)} [IsProbabilityMeasure P]
variable {Q : Measure Ω} [IsProbabilityMeasure Q]
variable {w : I → ℝ} {Y : I → Ω → PairIndex → ℝ} {ρ d : ℝ}
variable {x y : Network} {K U : Set Network}

private theorem bounded_feature (j : Index) : InRange (feature j) := by
  rcases j with _ | ⟨i,b⟩
  · intro y
    simp only [feature,zeroTest]
    split <;> simp
  · exact fun _ => laplace_range _ _

private theorem measured_feature (j : Index) : Measurable (feature j) := by
  rcases j with _ | ⟨i,b⟩
  · simp only [feature]
    exact Measurable.ite (measurableSet_le (measurable_pi_apply _) measurable_const)
      measurable_const measurable_const
  · simp only [feature,laplace]
    fun_prop

omit [IsProbabilityMeasure P] in
theorem expected_signature (h : Marginals x P) :
    ideal (expectation P) feature = signature x := by
  funext j
  rcases j with _ | ⟨i,b⟩
  · change (∫ y, zeroTest (0,false) y ∂P) = (0:ℝ)
    have hh := test_shift (show (0:ℝ) < 1 by norm_num) ((0:Fin 3),false) 0
    simp only [Function.iterate_zero,Function.comp_id,Nat.cast_zero,zero_mul] at hh
    rw [hh,integral_indicator_one (measurableSet_le (measurable_pi_apply _) measurable_const),
      measureReal_def,h.positive,ENNReal.toReal_zero]
  · exact h.waiting i (laplace (order b)) (by unfold laplace; fun_prop) (laplace_range _)

omit [IsProbabilityMeasure Q] in
theorem report_sample (h : Reports Q w Y P ρ d) :
    Sampling Q w Y (dates d) feature (expectation P) ρ := by
  have hall (j : Index × Bool) : Measurable (score (dates d) feature j) := by
    have hd : Measurable (dates (V := PairIndex) d) :=
      Measurable.of_eval (by intro i; unfold dates clip; fun_prop)
    unfold score
    split
    · exact (measured_feature _).comp hd
    · exact measured_feature _
  refine ⟨h.rate, valid_probability P, bounded_feature, h.nonneg,h.unit,
    fun i j => (hall j).comp (h.measured i), fun j => h.independent.comp
      (fun _ => score (dates d) feature j) (fun _ => hall j), fun i j => ?_⟩
  exact h.law i _ (hall j) (fun _ => by unfold score; split <;> exact bounded_feature _ _)

theorem identify_network (hx : legal x) (hy : legal y) (hd : 0 < d)
    {R : Measure (PairIndex → ℝ)} [IsProbabilityMeasure R]
    {σ : ℝ} (hr : ErrorRate ρ) (hs : ErrorRate σ)
    (hp : Marginals x P) (hq : Marginals y R)
    (he : mean ρ (dates d) (expectation P) feature = mean σ (dates d) (expectation R) feature) :
    x = y ∧ ρ = σ := by
  have h₁ := (calibrator hd hr (0,false) P hp.positive).2.2
  have h₂ := (calibrator hd hs (0,false) R hq.positive).2.2
  have h₃ := congrFun he (none,false)
  have h₄ := congrFun he (none,true)
  have heq : ρ = σ := h₁.symm.trans ((congrArg₂ (· / ·) h₃ h₄).trans h₂)
  subst σ
  refine ⟨network_unique hx hy ?_,rfl⟩
  rw [← expected_signature hp,← expected_signature hq]
  funext j
  exact (correction hr (valid_probability P) (bounded_feature j) (dates d)).symm.trans
    ((congrArg₂ (invert ρ) (congrFun he (j,false)) (congrFun he (j,true))).trans
      (correction hs (valid_probability R) (bounded_feature j) (dates d)))

theorem network_coverage (h : Reports Q w Y P ρ d) (hp : Marginals x P)
    {α : ℝ} (hα : 0 < α) (h1 : α ≤ 1) :
    Q.real {z | ¬ Enclosure (estimate w Y (dates d) feature z) (radius Index w α) ρ
      (signature x) none (mean ρ (dates d) (expectation P) feature (none,true))} ≤ α := by
  rw [← expected_signature hp]
  exact finite_sample (report_sample h) none (congrFun (expected_signature hp) none) hα h1

theorem network_consistency (hk : IsCompact K) (hK : ∀ x ∈ K, legal x)
    (hx : x ∈ K) (hu : IsOpen U) (hxu : x ∈ U)
    (hp : Marginals x P)
    {B L : ℕ → Type*} [∀ n, MeasurableSpace (B n)] [∀ n, Fintype (L n)]
    (ν : ∀ n, Measure (B n)) [∀ n, IsProbabilityMeasure (ν n)]
    (Z : ∀ n, L n → B n → PairIndex → ℝ) (u : ∀ n, L n → ℝ)
    (sample : ∀ n, Reports (ν n) (u n) (Z n) P ρ d)
    (hw : Tendsto (fun n => scale (u n)) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => (ν n).real {z | ¬ NetworkRegion K U x
      (estimate (u n) (Z n) (dates d) feature z) (shrinking (u n)) ρ δ}) atTop (𝓝 0) := by
  obtain ⟨ε,hε,hsep⟩ := separated hk hK hx hu hxu
  have hg := sample 0
  have hv := (observed_positive hg.rate (valid_probability P) (bounded_feature none) (dates d)).mp
    (calibrator hg.step hg.rate (0,false) P hp.positive).1
  have hlim := consistent ν Z (fun n => report_sample (sample n)) none
    (congrFun (expected_signature hp) none) hv hw (lt_min hε hδ)
  rw [expected_signature hp] at hlim
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => measureReal_mono ?_) hlim
  intro z hf hl
  refine hf ⟨hl.1, fun y hy σ hs hfit => ?_⟩
  obtain ⟨ha,hb⟩ := hl.2 σ (signature y) hs (signature_range (hK y hy)) rfl hfit
  exact ⟨hsep y hy (fun j => (hb j).trans_le (min_le_left _ _)),
    ha.trans_le (min_le_right _ _)⟩

end CalibratedDates
