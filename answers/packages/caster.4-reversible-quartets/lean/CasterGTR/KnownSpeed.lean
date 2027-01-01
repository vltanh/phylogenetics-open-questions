module

public import CasterGTR.MixedOrder
public import CasterGTR.MixedLaw
public import CasterGTR.Multiplier

/-!
# Inversion with a known distribution of the shared speed

When the ancestral rate is constant, the pair transition matrix
scales each positive decay mode by a strictly decreasing function of
the species path length. This holds for arbitrary terminal rate functions.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Phylogenetics Caster Wastral Finset
open Real (exp exp_pos)

namespace CasterGTR.Calibration.KnownSpeed

variable {Ω X : Type*} [MeasurableSpace Ω] [Fintype X] [DecidableEq X]
  {ν : Measure Ω} {g : Ω → ℝ} {R : MSCRateField X} {k u : ℝ}

/-- A random multiplier scales the entire baseline rate field. -/
def scaled (R : MSCRateField X) (g : Ω → ℝ) (ω : Ω) : MSCRateField X :=
  fun D t => g ω * R D t

omit [Fintype X] [DecidableEq X] in
theorem rate_law [IsProbabilityMeasure ν] (hR : IsRateLaw (Measure.dirac ()) (fun _ => R))
    (hm : Measurable g) (hg : ∀ ω, 0 < g ω) : IsRateLaw ν (scaled R g) where
  probability := inferInstance
  measurable D := (hm.comp measurable_fst).mul
    ((hR.measurable D).comp ((measurable_const (a := ())).prodMk measurable_snd))
  pos ω D t := mul_pos (hg ω) (hR.pos () D t)
  intervalIntegrable _ D a b := (hR.intervalIntegrable () D a b).const_mul _

/-- Pair attenuation, averaged over the exponential wait and the shared speed. -/
def response (ν : Measure Ω) (g : Ω → ℝ) (k u d : ℝ) : ℝ :=
  ∫ ω, exp (-k * g ω * d) / (1 + 2*k*g ω*u) ∂ν

private theorem integrable_response [IsProbabilityMeasure ν] (hm : Measurable g)
    (hg : ∀ ω, 0 < g ω) (hk : 0 < k) (hu : 0 < u) {d : ℝ} (hd : 0 ≤ d) :
    Integrable (fun ω => exp (-k * g ω * d) / (1 + 2*k*g ω*u)) ν := by
  apply Mixed.bounded (by fun_prop)
  intro ω
  have h := hg ω
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  refine le_trans (Real.exp_le_one_iff.mpr ?_) (le_add_of_nonneg_right (by positivity))
  rw [neg_mul, neg_mul]
  exact neg_nonpos.mpr (by positivity)

/-- Paper `eq:known`. The transform has a unique inverse on its range. -/
theorem strict [IsProbabilityMeasure ν] (hm : Measurable g)
    (hg : ∀ ω, 0 < g ω) (hk : 0 < k) (hu : 0 < u) :
    StrictAntiOn (response ν g k u) (Set.Ici 0) := by
  intro a ha b hb hab
  refine Mixed.strict_mean (integrable_response hm hg hk hu hb)
    (integrable_response hm hg hk hu ha) (fun ω => ?_)
  have h := hg ω
  apply div_lt_div_of_pos_right _ (by positivity)
  rw [Real.exp_lt_exp]
  exact mul_lt_mul_of_neg_left hab (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hk) h)

variable (σ : SpeciesTree X) (hR : IsRateLaw (Measure.dirac ()) (fun _ => R))
  (ha : ∀ D, 1 < D.card → ∀ t, R D t = u)
include hR ha

private theorem path (x y : X) (hxy : x ≠ y) {t : ℝ} (ht : 0 ≤ t) :
    distance σ R x y t = distance σ R x y 0 + 2*u*t := by
  rw [← sub_eq_iff_eq_add', distance_sub σ hR x y ht, height_sub σ hR]
  have he : (∫ s in speciesHeight σ {x,y}..speciesHeight σ {x,y} + t,
      R (mscBranchAt σ {x} s) s) =
      ∫ _ in speciesHeight σ {x,y}..speciesHeight σ {x,y} + t, u := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le (le_add_of_nonneg_right ht)] at hs
    have hin := Mixed.in_above σ (x := x) (y := y) hs.1
    exact ha _ (Finset.one_lt_card.mpr ⟨x,hin.1,y,hin.2,hxy⟩) _
  rw [he, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Paper `eq:known`. The mean eigenvalue in the pair matrix depends on
the species distance through the same transform for every pair. -/
theorem mean (hg : ∀ ω, 0 < g ω) (hk : 0 ≤ k) (hu : 0 < u) (x y : X) (hxy : x ≠ y) :
    (∫ ω, decay σ (scaled R g ω) k x y ∂ν) =
      response ν g k u (distance σ R x y 0) := by
  apply integral_congr_ae
  refine ae_of_all _ fun ω => ?_
  have he (t : ℝ) : distance σ (scaled R g ω) x y t = g ω * distance σ R x y t := by
    simp only [distance, height, scaled, intervalIntegral.integral_const_mul, mul_add]
  have hc := Multiplier.component_integral hk hu (hg ω) (distance σ R x y 0) 0 0
  simp only [Multiplier.component, add_zero, zero_add, mul_zero] at hc
  refine Eq.trans ?_ hc
  apply integral_congr_ae
  filter_upwards [ae_nonneg_expMeasure 1] with t ht
  rw [he, path σ hR ha x y hxy ht, ← mul_assoc (-k)]


/-- The observed conditional matrix uniquely determines the distance through
any positive decay mode of the known generator. Paper `eq:known`. -/
theorem identify [IsProbabilityMeasure ν] (hm : Measurable g) (hg : ∀ ω, 0 < g ω)
    {α : Type*} [Fintype α] [DecidableEq α] {Q : Matrix α α ℝ}
    {b : Module.Basis α ℝ (α → ℝ)} {f : α → ℝ}
    (hQ : IsRateMatrix Q) (hb : ∀ i, Repeated.Mode Q (f i) (b i)) (i : α)
    (hk : 0 < f i) (hu : 0 < u) (x y : X) (hxy : x ≠ y) {d : ℝ} (hd : 0 ≤ d) :
    (Mixed.averageMatrix σ ν (scaled R g) Q x y).mulVec (b i) =
      response ν g (f i) u d • b i ↔ d = distance σ R x y 0 := by
  rw [Mixed.average_scales σ (rate_law hR hm hg) hQ hb x y i]
  dsimp only
  rw [mean σ hR ha hg hk.le hu x y hxy]
  constructor
  · intro h
    have he := congrArg (fun v => b.repr v i) h
    simp at he
    exact (strict (ν := ν) hm hg hk hu).injOn hd (distance_nonneg σ hR x y le_rfl) he.symm
  · rintro rfl
    rfl

private theorem to_root (x y : X) (hxy : x ≠ y) :
    distance σ R x y 0 =
      height σ R x (speciesHeight σ univ) + height σ R y (speciesHeight σ univ) -
        2*u*(speciesHeight σ univ - speciesHeight σ {x,y}) := by
  rw [eq_sub_iff_add_eq, ← path σ hR ha x y hxy (sub_nonneg.mpr (Mixed.root_ge σ x y)),
    distance, add_sub_cancel]

/-- After inversion the displayed pair sum is strictly smallest.
Paper `eq:known`. -/
theorem four_point (hu : 0 < u) {e : Fin 4 ↪ X} {S : QuartetSpeciesTree}
    (hS : S.IsInducedBy σ e) :
    let D := fun i j => distance σ R (e i) (e j) 0
    D 0 1 + D 2 3 < D 0 2 + D 1 3 ∧ D 0 2 + D 1 3 = D 0 3 + D 1 2 := by
  obtain ⟨A, hA, h0, h1, h2, h3⟩ := ExactClock.induced_cherry hS
  obtain ⟨h02, h12⟩ := ExactClock.cherry_heights hA h0 h1 h2
  obtain ⟨h03, h13⟩ := ExactClock.cherry_heights hA h0 h1 h3
  have hlt : speciesHeight σ {e 0,e 1} + speciesHeight σ {e 2,e 3} <
      speciesHeight σ {e 0,e 2} + speciesHeight σ {e 0,e 3} := by
    rcases ExactClock.triple_heights σ (e 0) (e 2) (e 3) with h | h <;> linarith
  dsimp only
  have he (i j : Fin 4) (hij : i ≠ j) := to_root σ hR ha (e i) (e j) (e.injective.ne hij)
  rw [he 0 1 (by decide), he 2 3 (by decide), he 0 2 (by decide), he 1 3 (by decide),
    he 0 3 (by decide), he 1 2 (by decide), ← h12, ← h13]
  constructor
  · linarith only [mul_lt_mul_of_pos_left hlt hu]
  · ring

end CasterGTR.Calibration.KnownSpeed
