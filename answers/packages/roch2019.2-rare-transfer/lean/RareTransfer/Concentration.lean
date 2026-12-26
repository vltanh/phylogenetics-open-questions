module

public import RareTransfer.Defs

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal Function

namespace RareTransfer

private noncomputable def finiteLaw {X : Type} [Fintype X] (p : X → ℝ) (hp : IsLaw p) : PMF X :=
  PMF.ofFintype (fun x => ENNReal.ofReal (p x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hp.1 x), hp.2, ENNReal.ofReal_one])

private theorem finiteLaw_apply {X : Type} [Fintype X] (p : X → ℝ) (hp : IsLaw p) (x : X) :
    finiteLaw p hp x = ENNReal.ofReal (p x) := rfl

private theorem finiteLaw_expect {X : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (p g : X → ℝ) (hp : IsLaw p) : ∫ x, g x ∂(finiteLaw p hp).toMeasure = expect p g := by
  rw [PMF.integral_eq_sum]
  simp only [finiteLaw_apply, ENNReal.toReal_ofReal (hp.1 _), smul_eq_mul, expect]

private theorem finite_product_mass {X : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {k : ℕ} (p : Fin k → X → ℝ) (laws : ∀ i, IsLaw (p i)) (s : Set (Fin k → X)) :
    (Measure.pi (fun i => (finiteLaw (p i) (laws i)).toMeasure)).real s =
      ∑ xs, if xs ∈ s then lociMass p xs else 0 := by
  classical
  let μ := Measure.pi (fun i => (finiteLaw (p i) (laws i)).toMeasure)
  have hsingleton (xs : Fin k → X) : μ.real {xs} = lociMass p xs := by
    rw [measureReal_def, ← Set.univ_pi_singleton]
    change ((Measure.pi (fun i => (finiteLaw (p i) (laws i)).toMeasure))
      (Set.univ.pi fun i => {xs i})).toReal = _
    rw [Measure.pi_pi, ENNReal.toReal_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), finiteLaw_apply,
      ENNReal.toReal_ofReal ((laws i).1 _)]
  let cell (xs : Fin k → X) : Set (Fin k → X) := if xs ∈ s then {xs} else ∅
  have union : ⋃ x, cell x = s := by
    ext x
    simp only [Set.mem_iUnion, cell]
    constructor
    · rintro ⟨y, hy⟩
      by_cases hs : y ∈ s
      · have hxy : x = y := by simpa [hs] using hy
        rwa [hxy]
      · simp [hs] at hy
    · intro hx
      exact ⟨x, by simp [hx]⟩
  have hdisj : Pairwise (Disjoint on cell) := by
    intro x y hxy
    change Disjoint (cell x) (cell y)
    by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;> simp [cell, hx, hy, hxy]
  have hm : ∀ x, MeasurableSet (cell x) := by
    intro x
    by_cases hx : x ∈ s <;> simp [cell, hx]
  calc
    μ.real s = μ.real (⋃ x, cell x) := congrArg μ.real union.symm
    _ = ∑ xs, μ.real (cell xs) := measureReal_iUnion_fintype hdisj hm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro xs _
      by_cases hx : xs ∈ s <;> simp [cell, hx, hsingleton]

/-- A product of independent finite locus laws satisfies the two-rival Hoeffding bound. -/
theorem finite_sample_bound {X : Type} [Fintype X] {k : ℕ}
    (p : Fin k → X → ℝ) (laws : ∀ i, IsLaw (p i))
    (g : Fin k → Split → X → ℝ) (target : Split)
    (gamma C : ℝ) (positiveGap : 0 < gamma) (positiveBound : 0 < C)
    (meanBound : ∀ i t, t ≠ target → gamma ≤ expect (p i) (g i t))
    (rangeBound : ∀ i t x, t ≠ target → |g i t x| ≤ C) :
    failingMass p g target ≤ 2 * Real.exp (-(k : ℝ) * gamma^2 / (2 * C^2)) := by
  classical
  let : MeasurableSpace X := ⊤
  let : MeasurableSingletonClass X := ⟨fun _ => trivial⟩
  let ν (i : Fin k) := (finiteLaw (p i) (laws i)).toMeasure
  let μ := Measure.pi ν
  let fail (t : Split) : Set (Fin k → X) := {x | (∑ i, g i t (x i)) ≤ 0}
  let rivals := (Finset.univ : Finset Split).erase target
  have hfail : failingMass p g target = μ.real (⋃ t ∈ rivals, fail t) := by
    rw [finite_product_mass p laws]
    unfold failingMass
    apply Finset.sum_congr rfl
    intro x _
    have hx : (∃ t, t ≠ target ∧ (∑ i, g i t (x i)) ≤ 0) ↔ x ∈ ⋃ t ∈ rivals, fail t := by
      simp [fail, rivals]
    exact ite_congr (propext hx) (fun _ => rfl) (fun _ => rfl)
  have hbound (t : Split) (ht : t ≠ target) :
      μ.real (fail t) ≤ Real.exp (-(k : ℝ) * gamma^2 / (2 * C^2)) := by
    let m (i : Fin k) := expect (p i) (g i t)
    let Y (i : Fin k) (x : X) := m i - g i t x
    let var (i : Fin k) (x : Fin k → X) := Y i (x i)
    let c : ℝ≥0 := ⟨C, positiveBound.le⟩
    have hmeas (i : Fin k) : Measurable (Y i) := measurable_of_countable _
    have hindep : iIndepFun var μ := iIndepFun_pi (fun i => (hmeas i).aemeasurable)
    have bnd (i : Fin k) : HasSubgaussianMGF (var i) (c ^ 2) μ := by
      have hzero : ∫ x, var i x ∂μ = 0 := by
        change ∫ x : Fin k → X, Y i (x i) ∂Measure.pi ν = 0
        rw [integral_comp_eval (hmeas i).aestronglyMeasurable]
        change (∫ x, m i - g i t x ∂(finiteLaw (p i) (laws i)).toMeasure) = 0
        rw [integral_sub (integrable_const _) Integrable.of_finite, integral_const,
          finiteLaw_expect, probReal_univ, one_smul]
        exact sub_self _
      have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
        (μ := μ) (a := m i - C) (b := m i + C)
        (((hmeas i).comp (measurable_pi_apply i)).aemeasurable)
        (ae_of_all _ (fun x => by
          have hg := abs_le.mp (rangeBound i t (x i) ht)
          apply Set.mem_Icc.mpr
          dsimp [Y]
          constructor <;> linarith)) hzero
      have hc : ‖(m i + C) - (m i - C)‖₊ / 2 = c := by
        ext
        simp only [NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_ofNat]
        change |m i + C - (m i - C)| / 2 = C
        rw [show m i + C - (m i - C) = 2 * C by ring, abs_of_nonneg (by positivity)]
        ring
      simpa only [hc, var, Function.comp_def] using h
    have he := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep
      (s := (Finset.univ : Finset (Fin k))) (fun i _ => bnd i)
      (show 0 ≤ (k : ℝ) * gamma by positivity)
    have hsubset : fail t ⊆ {x | (k : ℝ) * gamma ≤ ∑ i, var i x} := by
      intro x hx
      have hm : (k : ℝ) * gamma ≤ ∑ i, m i := calc
        _ = ∑ _i : Fin k, gamma := by simp [nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum (fun i _ => meanBound i t ht)
      have hx' : ∑ i, g i t (x i) ≤ 0 := hx
      simp only [Set.mem_ofPred_eq, var, Y, Finset.sum_sub_distrib]
      linarith
    refine (measureReal_mono hsubset).trans (he.trans_eq ?_)
    congr 1
    rw [show (∑ _i : Fin k, c^2) = (k : ℝ≥0) * c^2 by simp [nsmul_eq_mul]]
    simp only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow]
    change -((k : ℝ) * gamma)^2 / (2 * ((k : ℝ) * C^2)) =
      -(k : ℝ) * gamma^2 / (2 * C^2)
    by_cases hk : k = 0
    · simp [hk]
    · have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
      field_simp [hk', positiveBound.ne']
  calc
    _ = μ.real (⋃ t ∈ rivals, fail t) := hfail
    _ ≤ ∑ t ∈ rivals, μ.real (fail t) := measureReal_biUnion_finset_le rivals fail
    _ ≤ ∑ t ∈ rivals, Real.exp (-(k : ℝ) * gamma^2 / (2 * C^2)) := by
      apply Finset.sum_le_sum
      intro t ht
      exact hbound t (Finset.mem_erase.mp ht).1
    _ = _ := by
      have hcard : rivals.card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        decide
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
      norm_num

end RareTransfer
