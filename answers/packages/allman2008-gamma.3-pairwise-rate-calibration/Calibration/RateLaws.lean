import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic

/-! Rigidity on a Laplace sampling lattice and explicit quartet inverses. -/
open MeasureTheory
open scoped Polynomial NNReal
namespace RateCalibration

abbrev UnitRateCoordinate := Set.Icc (0 : ℝ) 1

private theorem integrablePoly (μ : Measure UnitRateCoordinate) [IsProbabilityMeasure μ]
    (p : ℝ[X]) : Integrable (fun x : UnitRateCoordinate => p.eval x.val) μ :=
  (p.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The law of exp(-δR) is determined by Laplace readings on integer multiples of δ.
The compact coordinate includes both endpoints. -/
theorem compact_moment_determination (μ ν : Measure UnitRateCoordinate)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : ∀ n : ℕ, ∫ x, (x.val : ℝ)^n ∂μ = ∫ x, (x.val : ℝ)^n ∂ν) : μ = ν := by
  have poly (p : ℝ[X]) :
      ∫ x : UnitRateCoordinate, p.eval x.val ∂μ = ∫ x : UnitRateCoordinate, p.eval x.val ∂ν := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.eval_add, integral_add (integrablePoly μ p) (integrablePoly μ q),
        integral_add (integrablePoly ν p) (integrablePoly ν q), hp, hq]
    | monomial n c => simp only [Polynomial.eval_monomial, integral_const_mul, hm]
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have near (ρ : Measure UnitRateCoordinate) [IsProbabilityMeasure ρ] (p : ℝ[X]) (ε : ℝ)
      (h : ∀ x : UnitRateCoordinate, ‖p.eval x.val - f x‖ ≤ ε) :
      |(∫ x : UnitRateCoordinate, p.eval x.val ∂ρ) - ∫ x, f x ∂ρ| ≤ ε := by
    rw [← integral_sub (integrablePoly ρ p)
      (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    simpa using norm_integral_le_of_norm_le_const (μ := ρ) (Filter.Eventually.of_forall h)
  by_contra hne
  let gap := |(∫ x, f x ∂μ) - ∫ x, f x ∂ν|
  have hg : 0 < gap := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap 0 1 f.toContinuousMap (gap/3) (by linarith)
  have he : ∀ x : UnitRateCoordinate, ‖p.eval x.val - f x‖ ≤ gap/3 := by
    intro x
    exact ((ContinuousMap.norm_lt_iff _ (by linarith : 0 < gap/3)).mp hp x).le
  have h₁ := abs_le.mp (near μ p _ he)
  have h₂ := abs_le.mp (near ν p _ he)
  have h₃ := poly p
  have bound : gap ≤ 2*(gap/3) := by
    dsimp [gap] at ⊢
    apply abs_le.mpr
    constructor <;> change _ ≤ _ <;> linarith
  linarith

/-- Iterating an extended translation identity gives the entire sampling lattice. -/
theorem translated_grid (h : ℝ → ℝ) (δ C : ℝ) (hδ : 0 ≤ δ) (hz : h 0 = 0)
    (shift : ∀ x ≥ 0, h (x + δ) = h x + C) (n : ℕ) :
    h (n * δ) = n * C := by
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    push_cast
    rw [add_mul, one_mul, shift _ (by positivity), ih, add_mul, one_mul]

noncomputable def decayCoordinate (s r : ℝ≥0) : UnitRateCoordinate :=
  ⟨Real.exp (-(s : ℝ) * r), Real.exp_nonneg _,
   Real.exp_le_one_iff.mpr (by exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr s.2) r.2)⟩

private theorem coordinate_measurable (s : ℝ≥0) : Measurable (decayCoordinate s) := by
  apply Continuous.measurable
  apply Continuous.subtype_mk
  exact Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)

/-- Equality on two positive Laplace grids identifies both step sizes and both
mean-one rate laws. No moment assumption beyond the two means is needed. -/
theorem normalized_laplace_grid (μ ν : Measure ℝ≥0) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (s t : ℝ≥0) (hs : 0 < s)
    (hμ : ∫ r : ℝ≥0, (r : ℝ) ∂μ = 1) (hν : ∫ r : ℝ≥0, (r : ℝ) ∂ν = 1)
    (grid : ∀ n : ℕ, ∫ r, Real.exp (n * (-(s : ℝ) * (r : ℝ))) ∂μ =
                      ∫ r, Real.exp (n * (-(t : ℝ) * (r : ℝ))) ∂ν) :
    s = t ∧ μ = ν := by
  let P := μ.map (decayCoordinate s)
  let Q := ν.map (decayCoordinate t)
  letI : IsProbabilityMeasure P := isProbabilityMeasure_map (coordinate_measurable s).aemeasurable
  letI : IsProbabilityMeasure Q := isProbabilityMeasure_map (coordinate_measurable t).aemeasurable
  have equal : P = Q := by
    apply compact_moment_determination
    intro n
    change (∫ x : UnitRateCoordinate, x.val ^ n ∂(μ.map _)) = _
    have measurableMoment : Measurable (fun x : UnitRateCoordinate => x.val ^ n) :=
      measurable_subtype_coe.pow_const _
    rw [integral_map (coordinate_measurable s).aemeasurable measurableMoment.aestronglyMeasurable]
    change _ = ∫ x : UnitRateCoordinate, x.val ^ n ∂(ν.map _)
    rw [integral_map (coordinate_measurable t).aemeasurable measurableMoment.aestronglyMeasurable]
    simpa only [decayCoordinate, Real.exp_nat_mul] using grid n
  let readLog := fun x : UnitRateCoordinate => -Real.log x.val
  have ml : Measurable readLog := (Real.measurable_log.comp measurable_subtype_coe).neg
  have identity (a r : ℝ≥0) : readLog (decayCoordinate a r) = (a : ℝ)*r := by
    simp [readLog, decayCoordinate]
  have meanEq := congrArg (fun ρ : Measure UnitRateCoordinate => ∫ x, readLog x ∂ρ) equal
  change (∫ x, readLog x ∂(μ.map _)) = ∫ x, readLog x ∂(ν.map _) at meanEq
  rw [integral_map (coordinate_measurable s).aemeasurable ml.aestronglyMeasurable,
      integral_map (coordinate_measurable t).aemeasurable ml.aestronglyMeasurable] at meanEq
  simp only [identity, integral_const_mul, hμ, hν, mul_one] at meanEq
  have hst : s = t := NNReal.eq meanEq
  subst t
  refine ⟨rfl, ?_⟩
  let undo := fun x : UnitRateCoordinate => Real.toNNReal (readLog x / s)
  have mu : Measurable undo := continuous_real_toNNReal.measurable.comp (ml.div_const _)
  have undo_id : undo ∘ decayCoordinate s = id := by
    funext r
    simp [undo, identity, Function.comp_def, (show (s : ℝ) ≠ 0 by exact_mod_cast hs.ne')]
  have h := congrArg (fun ρ : Measure UnitRateCoordinate => ρ.map undo) equal
  simpa only [P, Q, Measure.map_map mu (coordinate_measurable s), undo_id, Measure.map_id] using h

/-- Once the analytic identity is extended to the positive half line, a constant
increment of the inverse-transform comparison forces equality of the rate laws. -/
theorem laplace_translation_identifies (μ ν : Measure ℝ≥0) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (s t : ℝ≥0) (hs : 0 < s) (h : ℝ → ℝ) (hz : h 0 = 0)
    (hμ : ∫ r : ℝ≥0, (r : ℝ) ∂μ = 1) (hν : ∫ r : ℝ≥0, (r : ℝ) ∂ν = 1)
    (shift : ∀ x ≥ 0, h (x + s) = h x + t)
    (matchL : ∀ x ≥ 0, ∫ r : ℝ≥0, Real.exp (-x * (r : ℝ)) ∂μ =
                     ∫ r : ℝ≥0, Real.exp (-h x * (r : ℝ)) ∂ν) :
    s = t ∧ μ = ν := by
  apply normalized_laplace_grid μ ν s t hs hμ hν
  intro n
  have H := matchL ((n : ℝ)*s) (by positivity)
  rw [translated_grid h s t s.2 hz shift n] at H
  simpa only [neg_mul, mul_neg, mul_assoc] using H

/-- Quadratic term separating two pairings at a nearly unresolved quartet. -/
theorem quartet_mixed_difference (a b c d : ℝ) :
    (a+b)^2+(c+d)^2-(a+c)^2-(b+d)^2 = 2*(a-d)*(b-c) := by ring

section DirectedCharacter
variable {α : Type*} [Fintype α]

/-- Conditional expectation under an edge transition kernel. -/
def act (K : α → α → ℝ) (f : α → ℝ) (a : α) : ℝ := ∑ b, K a b * f b

/-- Apply the kernels along a directed path, each carrying its sign decay. -/
def along : List ((α → α → ℝ) × ℝ) → (α → ℝ) → (α → ℝ)
  | [], f => f
  | e :: es, f => act e.1 (along es f)

theorem along_eigen (es : List ((α → α → ℝ) × ℝ)) (f : α → ℝ)
    (he : ∀ e ∈ es, ∀ a, act e.1 f a = e.2 * f a) (a : α) :
    along es f a = (es.map Prod.snd).prod * f a := by
  induction es generalizing a with
  | nil => simp [along]
  | cons e es ih =>
    have tail := ih (fun k hk => he k (List.mem_cons_of_mem _ hk))
    simp only [along, act, tail, List.map_cons, List.prod_cons]
    simp_rw [show ∀ b, e.1 a b * ((es.map Prod.snd).prod * f b) =
      (es.map Prod.snd).prod * (e.1 a b * f b) by intro b; ring]
    rw [← Finset.mul_sum]
    change _ * act e.1 f a = _
    rw [he e List.mem_cons_self a]
    ring

/-- Pair correlation for two conditionally independent paths with a known sign
character. The ancestor weights can be any normalized weights at this site rate. -/
theorem ancestral_sign_correlation (left right : List ((α → α → ℝ) × ℝ))
    (f weights : α → ℝ) (hw : ∑ a, weights a = 1) (hf : ∀ a, f a ^ 2 = 1)
    (hl : ∀ e ∈ left, ∀ a, act e.1 f a = e.2 * f a)
    (hr : ∀ e ∈ right, ∀ a, act e.1 f a = e.2 * f a) :
    ∑ a, weights a * (along left f a * along right f a) =
      (left.map Prod.snd).prod * (right.map Prod.snd).prod := by
  simp_rw [along_eigen left f hl, along_eigen right f hr]
  let x := (left.map Prod.snd).prod
  let y := (right.map Prod.snd).prod
  change ∑ a, weights a * (x * f a * (y * f a)) = x * y
  have term (a : α) : x * f a * (y * f a) = x * y := by
    calc
      _ = x * y * f a ^ 2 := by ring
      _ = _ := by rw [hf, mul_one]
  simp_rw [term]
  rw [← Finset.sum_mul, hw, one_mul]
end DirectedCharacter

/-- Inverting the three additive Kimura character lengths gives the first
integrated substitution rate. The other two follow by permuting coordinates. -/
theorem kimura_edge_inverse (a b c : ℝ) :
    (2*(a+c) + 2*(a+b) - 2*(b+c))/4 = a := by ring

/-- The inverse-Gaussian variance when the corrected four-point sums coincide. -/
theorem ig_quartet (a b c d v : ℝ) (hn : a^2+b^2-c^2-d^2 ≠ 0) :
    (a+v*a^2/2)+(b+v*b^2/2) = (c+v*c^2/2)+(d+v*d^2/2) ↔
      v = -2*(a+b-c-d)/(a^2+b^2-c^2-d^2) := by
  rw [eq_div_iff hn]
  constructor <;> intro h <;> linarith only [h]

/-- The invariant fraction when products of the shifted similarities coincide. -/
theorem invariant_quartet (a b c d p : ℝ) (hn : a+b-c-d ≠ 0) :
    (a-p)*(b-p) = (c-p)*(d-p) ↔ p = (a*b-c*d)/(a+b-c-d) := by
  rw [eq_div_iff hn]
  constructor <;> intro h <;> linarith only [h]

end RateCalibration
