import Mathlib

/-!
The quotient identifies matching chamber faces. Equality of the traces
gives the continuity criterion for the quotient density.
-/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PriorContinuityChallenge

/-- Cumulative sums convert waiting intervals to absolute event times. -/
def cumulativeMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if j ≤ i then 1 else 0

def cumulative (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  Matrix.toLin' (cumulativeMatrix n)

def Transported {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (R : X → X → Prop) : Y → Y → Prop :=
  fun y z => R (e.symm y) (e.symm z)

def Compatible {X : Type*} (R : X → X → Prop) (f : X → ℝ) : Prop :=
  ∀ x y, R x y → f x = f y

def HasContinuousDescent {X : Type*} [TopologicalSpace X]
    (R : X → X → Prop) (f : X → ℝ) : Prop :=
  ∃ F : Quot R → ℝ, Continuous F ∧ ∀ x, F (Quot.mk R x) = f x

def factorDensity {H C : Type*} (w : H → ℝ) (g : C → ℝ) (x : H × C) : ℝ :=
  w x.1 * g x.2

def mixedDensity {H C : Type*} (δ : ℝ) (w : H → ℝ)
    (g r : C → ℝ) (x : H × C) : ℝ :=
  δ * g x.2 + (w x.1 - δ) * r x.2

abbrev GapCone (n : ℕ) := {x : Fin n → ℝ // ∀ i, 0 ≤ x i}

/-- Two marker histories represent the same unresolved timed tree when their
positive waiting intervals carry the same lineage partition. -/
def FaceRelation {H P : Type*} {n : ℕ} (marker : H → Fin n → P)
    (x y : H × GapCone n) : Prop :=
  x.2 = y.2 ∧ ∀ i, x.2.val i ≠ 0 → marker x.1 i = marker y.1 i

def normalizedTaper {C : Type*} (g q : C → ℝ) (Q : ℝ) (x : C) : ℝ :=
  g x * q x / Q

def coalescentDensity {n : ℕ} (rates : Fin n → ℝ)
    (a A : ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  (∏ i, a (cumulative n x i)) *
    Real.exp (-∑ i, rates i * (A (cumulative n x i) -
      A (cumulative n x i - x i)))

def eventDensity {n : ℕ} (c : ℝ) (k : ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  c * ∏ i, k (cumulative n x i)

/-- Theorem 1(a): the full-dimensional Jacobian is one. -/
theorem cumulative_det (n : ℕ) : (cumulativeMatrix n).det = 1 := by
  have ht : (cumulativeMatrix n).IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    simp [cumulativeMatrix, not_le.mpr hij']
  rw [Matrix.det_of_isLowerTriangular (cumulativeMatrix n) ht]
  simp [cumulativeMatrix]

/-- Theorem 1(a): the actual Lebesgue pushforward identity. -/
theorem cumulative_volume_preserving (n : ℕ) :
    Measure.map (cumulative n) volume = volume := by
  have hn : (cumulativeMatrix n).det ≠ 0 := by rw [cumulative_det]; norm_num
  simpa [cumulative, cumulative_det] using
    (Real.map_matrix_volume_pi_eq_smul_volume_pi hn)

/-- Theorem 1(a): cumulative sums are a homeomorphism on the ambient space. -/
theorem cumulative_homeomorphism (n : ℕ) :
    ∃ e : (Fin n → ℝ) ≃ₜ (Fin n → ℝ), ∀ x, e x = cumulative n x := by
  let h : Invertible (cumulativeMatrix n) :=
    (cumulativeMatrix n).invertibleOfIsUnitDet (by rw [cumulative_det]; exact isUnit_one)
  let e := (cumulativeMatrix n).toLinearEquiv' h
  refine ⟨e.toContinuousLinearEquiv.toHomeomorph, ?_⟩
  intro x
  rfl


/-- Theorem 1(c): Gram determinant for an exactly fixed-root interval slice. -/
theorem fixed_root_gram_det (d : ℕ) :
    (1 + (Matrix.of fun (_ _ : Fin d) => (1 : ℝ)) : Matrix (Fin d) (Fin d) ℝ).det =
      (d : ℝ) + 1 := by
  let A : Matrix (Fin d) (Fin 1) ℝ := fun _ _ => 1
  let B : Matrix (Fin 1) (Fin d) ℝ := fun _ _ => 1
  have hAB : A * B = (Matrix.of fun (_ _ : Fin d) => (1 : ℝ)) := by
    ext i j
    rw [Matrix.mul_apply]
    simp [A,B]
  rw [← hAB, Matrix.det_one_add_mul_comm, Matrix.det_fin_one]
  rw [Matrix.add_apply, Matrix.mul_apply]
  simp [A, B, add_comm]

/-- Theorem 1(b): changing chart coordinates preserves the quotient topology. -/
theorem quotient_coordinate_homeomorphism {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (R : X → X → Prop) :
    Nonempty (Quot R ≃ₜ Quot (Transported e R)) := by
  let f : Quot R → Quot (Transported e R) :=
    Quot.map e (fun x y hxy => by simpa [Transported] using hxy)
  let g : Quot (Transported e R) → Quot R :=
    Quot.map e.symm (fun x y hxy => hxy)
  have hgf : Function.LeftInverse g f := by
    intro x
    refine Quot.inductionOn x ?_
    intro x
    change Quot.mk R (e.symm (e x)) = Quot.mk R x
    rw [e.symm_apply_apply]
  have hfg : Function.RightInverse g f := by
    intro y
    refine Quot.inductionOn y ?_
    intro y
    change Quot.mk _ (e (e.symm y)) = Quot.mk _ y
    rw [e.apply_symm_apply]
  refine ⟨{ toFun := f, invFun := g, left_inv := hgf, right_inv := hfg, continuous_toFun := ?_, continuous_invFun := ?_ }⟩
  · exact continuous_quot_map _ e.continuous
  · exact continuous_quot_map _ e.symm.continuous

/-- Theorem 2: necessary and sufficient face-trace condition, including continuity. -/
theorem quotient_descent_iff {X : Type*} [TopologicalSpace X]
    (R : X → X → Prop) (f : X → ℝ) :
    HasContinuousDescent R f ↔ Continuous f ∧ Compatible R f := by
  constructor
  · rintro ⟨F, hF, hFx⟩
    have heq : f = F ∘ Quot.mk R := by funext x; exact (hFx x).symm
    refine ⟨?_, ?_⟩
    · rw [heq]; exact hF.comp continuous_quot_mk
    · intro x y hxy
      rw [← hFx x, ← hFx y, Quot.sound hxy]
  · rintro ⟨hf, hc⟩
    exact ⟨Quot.lift f hc, continuous_quot_lift hc hf, fun _ => rfl⟩

/-- Theorem 3: a positive common-star trace forces a factorized topology weight to be constant. -/
theorem factorized_rigidity {H C : Type*}
    [TopologicalSpace H] [DiscreteTopology H] [TopologicalSpace C]
    (R : (H × C) → (H × C) → Prop)
    (sameCoordinates : ∀ x y, R x y → x.2 = y.2)
    (star : C) (commonStar : ∀ h k : H, R (h, star) (k, star))
    (g : C → ℝ) (hg : Continuous g) (hstar : g star ≠ 0) (w : H → ℝ) :
    HasContinuousDescent R (factorDensity w g) ↔ ∀ h k, w h = w k := by
  rw [quotient_descent_iff]
  constructor
  · rintro ⟨_, hc⟩ h k
    have hprod := hc (h, star) (k, star) (commonStar h k)
    exact mul_right_cancel₀ hstar hprod
  · intro hw
    refine ⟨?_, ?_⟩
    · exact ((continuous_of_discreteTopology : Continuous w).comp continuous_fst).mul
        (hg.comp continuous_snd)
    · intro x y hxy
      simp only [factorDensity, hw x.1 y.1, sameCoordinates x y hxy]

/-- Theorem 4(a): nonidentical marker histories can only be glued on a zero-gap face. -/
theorem face_relation_guard {H P : Type*} {n : ℕ} (marker : H → Fin n → P)
    (hm : Function.Injective marker) (r : GapCone n → ℝ)
    (hr : ∀ x, (∃ i, x.val i = 0) → r x = 0)
    (x y : H × GapCone n) (hxy : FaceRelation marker x y) :
    x.2 = y.2 ∧ (x.1 = y.1 ∨ r x.2 = 0) := by
  refine ⟨hxy.1, ?_⟩
  by_cases hlabel : x.1 = y.1
  · exact Or.inl hlabel
  · right
    apply hr
    by_contra hzero
    have hnz : ∀ i, x.2.val i ≠ 0 := by simpa only [not_exists] using hzero
    exact hlabel (hm (funext fun i => hxy.2 i (hnz i)))

/-- Theorem 4(b): the common-baseline construction has compatible traces. -/
theorem mixed_compatible {H C : Type*} (R : (H × C) → (H × C) → Prop)
    (δ : ℝ) (w : H → ℝ) (g r : C → ℝ)
    (guard : ∀ x y, R x y → x.2 = y.2 ∧ (x.1 = y.1 ∨ r x.2 = 0)) :
    Compatible R (mixedDensity δ w g r) := by
  intro x y hxy
  rcases guard x y hxy with ⟨hcoord, hlabel | hzero⟩
  · simp only [mixedDensity, hcoord, hlabel]
  · have hyzero : r y.2 = 0 := hcoord ▸ hzero
    simp [mixedDensity, hzero, hyzero, hcoord]

/-- Theorem 4(b): full topological descent of the constructed density. -/
theorem mixed_descends {H C : Type*}
    [TopologicalSpace H] [DiscreteTopology H] [TopologicalSpace C]
    (R : (H × C) → (H × C) → Prop) (δ : ℝ) (w : H → ℝ) (g r : C → ℝ)
    (hg : Continuous g) (hr : Continuous r)
    (guard : ∀ x y, R x y → x.2 = y.2 ∧ (x.1 = y.1 ∨ r x.2 = 0)) :
    HasContinuousDescent R (mixedDensity δ w g r) := by
  apply (quotient_descent_iff R _).2
  refine ⟨?_, mixed_compatible R δ w g r guard⟩
  exact (continuous_const.mul (hg.comp continuous_snd)).add
    ((((continuous_of_discreteTopology : Continuous w).comp continuous_fst).sub
      continuous_const).mul (hr.comp continuous_snd))

/-- Theorem 4(c): nonnegative weights and baseline give a nonnegative density. -/
theorem mixed_nonnegative {H C : Type*} (δ : ℝ) (w : H → ℝ) (g r : C → ℝ)
    (hδ : 0 ≤ δ) (hw : ∀ h, δ ≤ w h) (hg : ∀ x, 0 ≤ g x) (hr : ∀ x, 0 ≤ r x)
    (x : H × C) : 0 ≤ mixedDensity δ w g r x := by
  exact add_nonneg (mul_nonneg hδ (hg x.2))
    (mul_nonneg (sub_nonneg.mpr (hw x.1)) (hr x.2))

/-- Theorem 4(c): a positive common baseline is positive even on all singular faces. -/
theorem mixed_positive {H C : Type*} (δ : ℝ) (w : H → ℝ) (g r : C → ℝ)
    (hδ : 0 < δ) (hw : ∀ h, δ ≤ w h) (hg : ∀ x, 0 < g x) (hr : ∀ x, 0 ≤ r x)
    (x : H × C) : 0 < mixedDensity δ w g r x := by
  exact add_pos_of_pos_of_nonneg (mul_pos hδ (hg x.2))
    (mul_nonneg (sub_nonneg.mpr (hw x.1)) (hr x.2))

/-- Theorem 4(d): each ranked topology has exactly its requested mass. -/
theorem mixed_chamber_mass {H C : Type*} [MeasurableSpace C]
    (μ : Measure C) (δ : ℝ) (w : H → ℝ) (g r : C → ℝ)
    (hg : Integrable g μ) (hr : Integrable r μ)
    (hg1 : ∫ x, g x ∂μ = 1) (hr1 : ∫ x, r x ∂μ = 1) (h : H) :
    (∫ x, mixedDensity δ w g r (h, x) ∂μ) = w h := by
  simp only [mixedDensity]
  rw [integral_add (hg.const_mul δ) (hr.const_mul (w h - δ)),
    integral_const_mul, integral_const_mul, hg1, hr1]
  ring

/-- Theorem 4(d): the resulting sum of chamber masses is one. -/
theorem mixed_total_mass {H C : Type*} [Fintype H] [MeasurableSpace C]
    (μ : Measure C) (δ : ℝ) (w : H → ℝ) (g r : C → ℝ)
    (hg : Integrable g μ) (hr : Integrable r μ)
    (hg1 : ∫ x, g x ∂μ = 1) (hr1 : ∫ x, r x ∂μ = 1)
    (hw1 : ∑ h, w h = 1) :
    (∑ h, ∫ x, mixedDensity δ w g r (h, x) ∂μ) = 1 := by
  simpa only [mixed_chamber_mass μ δ w g r hg hr hg1 hr1] using hw1

/-- Theorem 4(e): a positive baseline exists for every positive finite mass vector. -/
theorem positive_baseline {H : Type*} [Fintype H] [Nonempty H]
    (w : H → ℝ) (hw : ∀ h, 0 < w h) : ∃ δ : ℝ, 0 < δ ∧ ∀ h, δ < w h := by
  classical
  let S := Finset.univ.image w
  have hS : S.Nonempty := Finset.univ_nonempty.image w
  have hmin : 0 < S.min' hS := by
    rcases Finset.mem_image.mp (Finset.min'_mem S hS) with ⟨h, _, heq⟩
    rw [← heq]
    exact hw h
  refine ⟨S.min' hS / 2, by positivity, ?_⟩
  intro h
  have hle : S.min' hS ≤ w h := Finset.min'_le S (w h) (Finset.mem_image.mpr ⟨h, by simp, rfl⟩)
  linarith

/-- Theorem 4(f): exact sampling mixture after selecting the requested topology. -/
theorem sampling_mixture (w δ g r : ℝ) (hw : w ≠ 0) :
    w * ((δ / w) * g + (1 - δ / w) * r) = δ * g + (w - δ) * r := by
  field_simp [hw]
  <;> ring

/-- Theorem 5(a): exact pointwise L1 cost of replacing the within-chamber law. -/
theorem mixed_l1_identity {H : Type*} [Fintype H] (δ : ℝ) (w : H → ℝ)
    (hw : ∀ h, δ ≤ w h) (hw1 : ∑ h, w h = 1) (g r : ℝ) :
    (∑ h, |(δ * g + (w h - δ) * r) - w h * g|) =
      (1 - (Fintype.card H : ℝ) * δ) * |r - g| := by
  have hterm : ∀ h, |(δ * g + (w h - δ) * r) - w h * g| =
      (w h - δ) * |r - g| := by
    intro h
    rw [show (δ * g + (w h - δ) * r) - w h * g = (w h - δ) * (r - g) by ring,
      abs_mul, abs_of_nonneg (sub_nonneg.mpr (hw h))]
  simp_rw [hterm]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, hw1]
  simp

/-- Theorem 5(b): tapering and renormalizing preserves unit mass. -/
theorem normalized_taper_mass {C : Type*} [MeasurableSpace C]
    (μ : Measure C) (g q : C → ℝ) (Q : ℝ)
    (hQ : Q ≠ 0) (hQdef : ∫ x, g x * q x ∂μ = Q) :
    (∫ x, normalizedTaper g q Q x ∂μ) = 1 := by
  simp only [normalizedTaper]
  rw [integral_div, hQdef, div_self hQ]

/-- Theorem 5(b): tapering gives a continuous density with a zero collision trace. -/
theorem normalized_taper_continuous {C : Type*} [TopologicalSpace C]
    (g q : C → ℝ) (Q : ℝ) (hg : Continuous g) (hq : Continuous q) :
    Continuous (normalizedTaper g q Q) := by
  exact (hg.mul hq).div_const Q

theorem normalized_taper_zero {C : Type*} (g q : C → ℝ) (Q : ℝ) (x : C)
    (hx : q x = 0) : normalizedTaper g q Q x = 0 := by
  simp [normalizedTaper, hx]

/-- Theorem 5(c): pointwise quantitative error before integrating. -/
theorem taper_error_bound (g q Q : ℝ) (hg : 0 ≤ g) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hQ0 : 0 < Q) (hQ1 : Q ≤ 1) :
    |g * q / Q - g| ≤ (g - g * q) + ((1 - Q) / Q) * (g * q) := by
  have hfirst : g * q - g ≤ 0 := by
    exact sub_nonpos.mpr (by simpa using mul_le_mul_of_nonneg_left hq1 hg)
  have hsecond : 0 ≤ ((1 - Q) / Q) * (g * q) :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hQ1) hQ0.le) (mul_nonneg hg hq0)
  have heq : g * q / Q - g = (g * q - g) + ((1 - Q) / Q) * (g * q) := by
    field_simp [ne_of_gt hQ0]
    <;> ring
  rw [heq]
  calc
    |g * q - g + (1 - Q) / Q * (g * q)| ≤
        |g * q - g| + |(1 - Q) / Q * (g * q)| := abs_add_le _ _
    _ = (g - g * q) + ((1 - Q) / Q) * (g * q) := by
      rw [abs_of_nonpos hfirst, abs_of_nonneg hsecond]
      ring

/-- Theorem 5(c): L1 error at most twice the removed mass. -/
theorem normalized_taper_l1 {C : Type*} [MeasurableSpace C]
    (μ : Measure C) (g q : C → ℝ) (Q : ℝ)
    (hg : Integrable g μ) (hgq : Integrable (fun x => g x * q x) μ)
    (hg0 : ∀ x, 0 ≤ g x) (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1)
    (hg1 : ∫ x, g x ∂μ = 1) (hQdef : ∫ x, g x * q x ∂μ = Q)
    (hQ0 : 0 < Q) (hQ1 : Q ≤ 1) :
    (∫ x, |normalizedTaper g q Q x - g x| ∂μ) ≤ 2 * (1 - Q) := by
  have hr : Integrable (normalizedTaper g q Q) μ := hgq.div_const Q
  have hu := (hg.sub hgq).add (hgq.const_mul ((1 - Q) / Q))
  calc
    (∫ x, |normalizedTaper g q Q x - g x| ∂μ) ≤
        ∫ x, (g x - g x * q x) + ((1 - Q) / Q) * (g x * q x) ∂μ := by
      apply integral_mono (hr.sub hg).abs hu
      intro x
      exact taper_error_bound (g x) (q x) Q (hg0 x) (hq0 x) (hq1 x) hQ0 hQ1
    _ = 2 * (1 - Q) := by
      have hint : Integrable (fun x => g x - g x * q x) μ := hg.sub hgq
      have hqint : Integrable (fun x => (1 - Q) / Q * (g x * q x)) μ := hgq.const_mul _
      rw [integral_add hint hqint,
        integral_sub hg hgq, integral_const_mul, hg1, hQdef]
      field_simp [ne_of_gt hQ0]
      <;> ring

/-- Theorem 6(a): a continuous demographic intensity and cumulative hazard give
continuous coalescent chamber densities; no positivity is needed for this statement. -/
theorem coalescent_continuous {n : ℕ} (rates : Fin n → ℝ) (a A : ℝ → ℝ)
    (ha : Continuous a) (hA : Continuous A) : Continuous (coalescentDensity rates a A) := by
  unfold coalescentDensity
  have hc : Continuous (cumulative n) := (cumulative n).continuous_of_finiteDimensional
  apply Continuous.mul
  · exact continuous_finsetProd (f := fun (i : Fin n) x => a (cumulative n x i)) Finset.univ (fun i _ => ha.comp ((continuous_apply i).comp hc))
  · apply Real.continuous_exp.comp
    apply Continuous.neg
    apply continuous_finsetSum (f := fun i x => rates i * (A (cumulative n x i) - A (cumulative n x i - x i))) Finset.univ
    intro i _
    exact continuous_const.mul ((hA.comp ((continuous_apply i).comp hc)).sub
      (hA.comp (((continuous_apply i).comp hc).sub (continuous_apply i))))

/-- Theorem 6(b): every continuous birth--death event kernel gives a continuous
chamber density, including finite positive-origin reconstructed models. -/
theorem event_density_continuous {n : ℕ} (c : ℝ) (k : ℝ → ℝ)
    (hk : Continuous k) : Continuous (eventDensity (n := n) c k) := by
  unfold eventDensity
  have hc : Continuous (cumulative n) := (cumulative n).continuous_of_finiteDimensional
  exact continuous_const.mul (continuous_finsetProd (f := fun i x => k (cumulative n x i)) Finset.univ
    (fun i _ => hk.comp ((continuous_apply i).comp hc)))


/-- Theorem 6(c): topology-independent continuous chamber densities descend. -/
theorem coordinate_density_descends {H C : Type*}
    [TopologicalSpace H] [TopologicalSpace C]
    (R : (H × C) → (H × C) → Prop)
    (sameCoordinates : ∀ x y, R x y → x.2 = y.2)
    (g : C → ℝ) (hg : Continuous g) :
    HasContinuousDescent R (fun x => g x.2) := by
  apply (quotient_descent_iff R _).2
  refine ⟨hg.comp continuous_snd, ?_⟩
  intro x y hxy
  exact congrArg g (sameCoordinates x y hxy)

/-- Theorem 7: density values can determine a metric only if the density is injective. -/
theorem density_metric_injective {X : Type*} [MetricSpace X]
    (p : X → ℝ) (D : ℝ → ℝ → ℝ)
    (hD : ∀ x y, dist x y = D (p x) (p y)) : Function.Injective p := by
  intro x y hxy
  apply dist_eq_zero.mp
  calc
    dist x y = D (p x) (p y) := hD x y
    _ = D (p x) (p x) := by rw [hxy]
    _ = dist x x := (hD x x).symm
    _ = 0 := dist_self x

/-- Theorem 7: a repeated prior value rules out even a finite multiplicative lower guarantee. -/
theorem density_metric_no_approximation {X : Type*} [MetricSpace X]
    (p : X → ℝ) (x y : X) (hxy : x ≠ y) (hp : p x = p y)
    (D : ℝ → ℝ → ℝ) (hdiag : ∀ s, D s s = 0) (K : ℝ) :
    ¬ (∀ a b, dist a b ≤ K * D (p a) (p b)) := by
  intro hbound
  have hz : dist x y ≤ 0 := by simpa [hp, hdiag] using hbound x y
  exact hxy (dist_eq_zero.mp (le_antisymm hz dist_nonneg))

/-- Theorem 5(d): an explicit smooth taper vanishing on every collision wall. -/
def wallTaper {n : ℕ} (β : ℝ) (x : GapCone n) : ℝ :=
  ∏ i, (1 - Real.exp (-β * x.val i))

theorem wall_taper_continuous {n : ℕ} (β : ℝ) :
    Continuous (wallTaper (n := n) β) := by
  unfold wallTaper
  apply continuous_finsetProd
  intro i _
  exact continuous_const.sub (Real.continuous_exp.comp
    (continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)))

theorem wall_taper_zero {n : ℕ} (β : ℝ) (x : GapCone n)
    (hx : ∃ i, x.val i = 0) : wallTaper β x = 0 := by
  rcases hx with ⟨i, hi⟩
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [hi]

theorem wall_taper_nonnegative {n : ℕ} (β : ℝ) (hβ : 0 ≤ β) (x : GapCone n) :
    0 ≤ wallTaper β x := by
  apply Finset.prod_nonneg
  intro i _
  apply sub_nonneg.mpr
  apply Real.exp_le_one_iff.mpr
  nlinarith [mul_nonneg hβ (x.property i)]

theorem wall_taper_le_one {n : ℕ} (β : ℝ) (hβ : 0 ≤ β) (x : GapCone n) :
    wallTaper β x ≤ 1 := by
  apply Finset.prod_le_one₀
  · intro i _
    apply sub_nonneg.mpr
    apply Real.exp_le_one_iff.mpr
    nlinarith [mul_nonneg hβ (x.property i)]
  · intro i _
    linarith [Real.exp_pos (-β * x.val i)]

theorem wall_taper_positive {n : ℕ} (β : ℝ) (hβ : 0 < β) (x : GapCone n)
    (hx : ∀ i, 0 < x.val i) : 0 < wallTaper β x := by
  apply Finset.prod_pos
  intro i _
  apply sub_pos.mpr
  apply Real.exp_lt_one_iff.mpr
  nlinarith [mul_pos hβ (hx i)]

/-- Theorem 8: a continuous calibration on the actual quotient preserves descent. -/
theorem soft_calibration_descends {X : Type*} [TopologicalSpace X]
    (R : X → X → Prop) (f : X → ℝ) (hf : HasContinuousDescent R f)
    (c : Quot R → ℝ) (hc : Continuous c) :
    HasContinuousDescent R (fun x => f x * c (Quot.mk R x)) := by
  rcases hf with ⟨F, hF, hFx⟩
  refine ⟨fun z => F z * c z, hF.mul hc, ?_⟩
  intro x
  exact congrArg (fun z => z * c (Quot.mk R x)) (hFx x)

end PriorContinuityChallenge
