module

public import SparseClades.Quartet

public section
noncomputable section
namespace SparseClades
open SparseCladesChallenge Finset Filter Topology MeasureTheory

variable {α Γ Θ : Type*} [DecidableEq α] [Fintype Γ] [MeasurableSpace Θ]
variable {U : Finset α} {S : Family α} {ν : Measure Θ} [IsProbabilityMeasure ν]
variable {T : Θ → Family α} {Q : Θ → GeneLaw S Γ}
variable {G : Rule α Γ} {τ : ℕ → ℝ}

theorem zone_lower_bound (E : Set Θ) (hE : MeasurableSet E)
    (inc : ∀ t ∈ E, Caterpillar S (T t) (population (Q t)))
    (hi : Integrable (fun t => if zone S (T t) (population (Q t)) then (1 : ℝ) else 0) ν) :
    ν.real E ≤ zoneMass ν T Q := by
  rw [← integral_indicator_one hE]
  refine integral_mono ((integrable_const _).indicator hE) hi ?_
  intro t
  by_cases ht : t ∈ E
  · simp only [Set.indicator_of_mem ht, (embedded_anomaly (inc t ht)).2, ite_true, Pi.one_apply, le_refl]
  rw [Set.indicator_of_notMem ht]
  dsimp only
  split <;> norm_num

theorem average_bound (m : ℕ) (hm : 0 < m) (ht : 0 < τ m) (f : Test)
    (D : ℝ) (hD : 0 ≤ D) (E : Set Θ) (hE : MeasurableSet E)
    (hg : ∀ t ∈ E, Signal U S (T t) (population (Q t)) (τ m) ∧
      Side S (T t) (population (Q t)) (zone S (T t) (population (Q t))) (τ m) ∧
      Valid (Q t) G ∧ meanSize (Q t) ≤ D)
    (ha : Integrable (fun t => rate U (T t) (Q t) G τ f m) ν)
    (hb : Integrable (fun t => testValue f false (zone S (T t) (population (Q t)))) ν) :
    |averageRate ν U T Q G τ f m -
        ∫ t, testValue f false (zone S (T t) (population (Q t))) ∂ν| ≤
      ν.real Eᶜ + S.card * D / ((m:ℝ) * (τ m)^2) := by
  let c := S.card * D / ((m:ℝ) * (τ m)^2)
  have hc : 0 ≤ c := by unfold c; positivity
  have ii : Integrable (Eᶜ.indicator (1 : Θ → ℝ)) ν := (integrable_const _).indicator hE.compl
  have lift : ν.real Eᶜ + c = ∫ t, Eᶜ.indicator 1 t + c ∂ν := by
    rw [integral_add ii (integrable_const c),
      integral_indicator_one hE.compl]
    simp
  unfold averageRate
  rw [← integral_sub ha hb, lift]
  refine abs_integral_le_integral_abs.trans (integral_mono (ha.sub hb).abs
    (((integrable_const _).indicator hE.compl).add (integrable_const c)) ?_)
  intro t
  dsimp only
  by_cases he : t ∈ E
  · rw [Set.indicator_of_notMem (show t ∉ Eᶜ from fun h => h he), zero_add]
    obtain ⟨hs,hz,hv,hb'⟩ := hg t he
    refine (finite_comparison m hm f _ ht hs hz hv).trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg _)) (by positivity)
  rw [Set.indicator_of_mem (show t ∈ Eᶜ from he), Pi.one_apply]
  have hr := rate_range U (T t) (Q t) G τ f m
  have hz : 0 ≤ testValue f false (zone S (T t) (population (Q t))) ∧
      testValue f false (zone S (T t) (population (Q t))) ≤ 1 := by
    unfold testValue
    split <;> simp
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem finite_improvement (m : ℕ) (hm : 0 < m) (ht : 0 < τ m)
    (D : ℝ) (hD : 0 ≤ D) (E : Set Θ) (hE : MeasurableSet E)
    (hg : ∀ t ∈ E, Signal U S (T t) (population (Q t)) (τ m) ∧
      Side S (T t) (population (Q t)) (zone S (T t) (population (Q t))) (τ m) ∧
      Valid (Q t) G ∧ meanSize (Q t) ≤ D)
    (ha : ∀ f, Integrable (fun t => rate U (T t) (Q t) G τ f m) ν)
    (hb : Integrable (fun t => if zone S (T t) (population (Q t)) then (1:ℝ) else 0) ν)
    (gap : 2 * (ν.real Eᶜ + S.card * D / ((m:ℝ) * (τ m)^2)) < zoneMass ν T Q) :
    averageRate ν U T Q G τ hybridError m < averageRate ν U T Q G τ greedyError m := by
  have ah := average_bound m hm ht hybridError D hD E hE hg (ha _) (by
    simp [hybridError,testValue])
  have ag := average_bound m hm ht greedyError D hD E hE hg (ha _) hb
  simp only [hybridError, testValue, Bool.false_eq_true, ↓reduceIte, integral_zero, sub_zero] at ah
  change |averageRate ν U T Q G τ greedyError m - zoneMass ν T Q| ≤ _ at ag
  linarith [(abs_le.mp ah).2,(abs_le.mp ag).1]

end SparseClades
