module

public import SparseClades.Risk

public section
noncomputable section
namespace SparseClades
open SparseCladesChallenge Finset Filter Topology MeasureTheory

variable {α Γ Θ : Type*} [DecidableEq α] [Fintype Γ] [MeasurableSpace Θ]
variable {U : Finset α} {S : Family α} {ν : Measure Θ} [IsProbabilityMeasure ν]
variable {T : Θ → Family α} {Q : Θ → GeneLaw S Γ}
variable {G : Rule α Γ} {τ : ℕ → ℝ}

omit [IsProbabilityMeasure ν] in
private theorem rate_dom (f : Test) (m : ℕ) :
    ∀ᵐ t ∂ν, ‖rate U (T t) (Q t) G τ f m‖ ≤ (1 : ℝ) := by
  refine Eventually.of_forall fun t => ?_
  have h := rate_range U (T t) (Q t) G τ f m
  rw [Real.norm_of_nonneg h.1]
  exact h.2

theorem average_range (f : Test) (m : ℕ) :
    0 ≤ averageRate ν U T Q G τ f m ∧ averageRate ν U T Q G τ f m ≤ 1 := by
  have nn : 0 ≤ᵐ[ν] (fun t => rate U (T t) (Q t) G τ f m) :=
    Eventually.of_forall fun t => (rate_range _ _ _ _ _ _ _).1
  refine ⟨integral_nonneg_of_ae nn, ?_⟩
  have h : ∫ t, rate U (T t) (Q t) G τ f m ∂ν ≤ ∫ _ : Θ, (1 : ℝ) ∂ν :=
    integral_mono_of_nonneg nn (integrable_const _)
      (Eventually.of_forall fun t => (rate_range _ _ _ _ _ _ _).2)
  simpa [averageRate] using h

theorem mixture_consistency (f : Test) (hf : ∀ y, f false y = false) (ht : Schedule τ)
    (h : ∀ᵐ t ∂ν, Signal U S (T t) (population (Q t)) 0)
    (meas : ∀ m, AEStronglyMeasurable (fun t => rate U (T t) (Q t) G τ f m) ν) :
    Tendsto (averageRate ν U T Q G τ f) atTop (𝓝 0) := by
  have limit : ∀ᵐ t ∂ν, Tendsto (fun m => rate U (T t) (Q t) G τ f m) atTop (𝓝 0) :=
    h.mono fun _ ha => independent_limit f hf ha ht
  have res := tendsto_integral_of_dominated_convergence
    (f := fun _ => (0 : ℝ)) (fun _ => (1:ℝ)) meas (integrable_const _) (rate_dom f) limit
  rw [integral_zero] at res
  exact res

theorem star_average (ht : Schedule τ)
    (h : ∀ᵐ t ∂ν, StarModel U S (T t) (population (Q t)))
    (meas : ∀ m, AEStronglyMeasurable (fun t => rate U (T t) (Q t) G τ hybridError m) ν) :
    Tendsto (averageRate ν U T Q G τ hybridError) atTop (𝓝 0) := by
  exact mixture_consistency _ (fun _ => rfl) ht (h.mono fun _ ht' => star_signal ht') meas

theorem anomaly_floor (f : Test) (hf : f false true = true) (ht : Schedule τ)
    (h : ∀ᵐ t ∂ν, Signal U S (T t) (population (Q t)) 0 ∧ Valid (Q t) G)
    (hz : MeasurableSet {t | zone S (T t) (population (Q t)) = true})
    (meas : ∀ m, AEStronglyMeasurable (fun t => rate U (T t) (Q t) G τ f m) ν) :
    zoneMass ν T Q ≤ liminf (averageRate ν U T Q G τ f) atTop := by
  let E := {t | zone S (T t) (population (Q t)) = true}
  let r := fun m t => rate U (T t) (Q t) G τ f m
  have restricted : Tendsto (fun m => ∫ t, E.indicator (r m) t ∂ν) atTop
      (𝓝 (zoneMass ν T Q)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun m => (meas m).indicator hz) (integrable_const _) ?_ ?_
    · intro m
      filter_upwards [rate_dom (ν := ν) (U := U) (T := T) (Q := Q) (G := G) (τ := τ) f m] with t hb
      by_cases he : t ∈ E
      · rw [Set.indicator_of_mem he]
        exact hb
      simp [he]
    filter_upwards [h] with t ht'
    by_cases he : t ∈ E
    · have z : zone S (T t) (population (Q t)) = true := he
      have ha : Anomaly S (T t) (population (Q t)) 0 := by
        classical
        simpa [zone] using z
      have reg : Regular U S (T t) (population (Q t)) := ⟨ht'.1, Or.inl ha⟩
      simpa [Set.indicator_of_mem he,r,z,testValue,hf] using comparison_limit f reg ht ht'.2
    · have z : ¬ zone S (T t) (population (Q t)) = true := he
      simp [he,z]
  have le : ∀ᶠ m in atTop, (∫ t, E.indicator (r m) t ∂ν) ≤ averageRate ν U T Q G τ f m := by
    apply Eventually.of_forall
    intro m
    have integr : Integrable (r m) ν :=
      (integrable_const (1:ℝ)).mono' (meas m) (rate_dom f m)
    apply integral_mono (integr.indicator hz) integr
    intro t
    by_cases he : t ∈ E
    · rw [Set.indicator_of_mem he]
    rw [Set.indicator_of_notMem he]
    exact (rate_range _ _ _ _ _ _ _).1
  have bounded : ∀ᶠ m in atTop, averageRate ν U T Q G τ f m ≤ 1 :=
    Eventually.of_forall fun m => (average_range _ _).2
  exact restricted.liminf_eq ▸
    liminf_le_liminf le restricted.isBoundedUnder_ge
      (isBoundedUnder_of_eventually_le bounded).isCoboundedUnder_ge

theorem mixture_gain (ht : Schedule τ)
    (h : ∀ᵐ t ∂ν, Signal U S (T t) (population (Q t)) 0 ∧ Valid (Q t) G)
    (hz : MeasurableSet {t | zone S (T t) (population (Q t)) = true})
    (meas : ∀ f m, AEStronglyMeasurable (fun t => rate U (T t) (Q t) G τ f m) ν)
    (r : ℝ) (hr : r < zoneMass ν T Q) :
    ∀ᶠ m in atTop, averageRate ν U T Q G τ hybridError m + r <
      averageRate ν U T Q G τ greedyError m ∧ r < averageRate ν U T Q G τ win m := by
  let c := (r + zoneMass ν T Q) / 2
  have low (f : Test) (hf : f false true = true) :
      ∀ᶠ m in atTop, c < averageRate ν U T Q G τ f m := by
    have hb : ∀ᶠ m in atTop, 0 ≤ averageRate ν U T Q G τ f m :=
      Eventually.of_forall fun m => (average_range _ _).1
    have lt : c < zoneMass ν T Q := by unfold c; linarith
    exact eventually_lt_of_lt_liminf
      (lt.trans_le (anomaly_floor f hf ht h hz (meas f))) (isBoundedUnder_of_eventually_ge hb)
  have small := mixture_consistency hybridError (fun _ => rfl) ht (h.mono fun _ ht' => ht'.1)
    (meas hybridError)
  have lt : r < c := by unfold c; linarith
  filter_upwards [small.eventually_lt_const (sub_pos.mpr lt),low greedyError rfl,low win rfl]
    with m hs hg hw
  exact ⟨by linarith,lt.trans hw⟩

theorem mixture_improvement (ht : Schedule τ)
    (h : ∀ᵐ t ∂ν, Signal U S (T t) (population (Q t)) 0 ∧ Valid (Q t) G)
    (hz : MeasurableSet {t | zone S (T t) (population (Q t)) = true})
    (meas : ∀ f m, AEStronglyMeasurable (fun t => rate U (T t) (Q t) G τ f m) ν)
    (positive : 0 < zoneMass ν T Q) :
    (∀ᶠ m in atTop, averageRate ν U T Q G τ hybridError m <
      averageRate ν U T Q G τ greedyError m) ∧
    Tendsto (fun m => averageRate ν U T Q G τ win m /
      (averageRate ν U T Q G τ win m + averageRate ν U T Q G τ loss m)) atTop (𝓝 1) ∧
    (1/2 < zoneMass ν T Q → ∀ᶠ m in atTop, 1/2 < averageRate ν U T Q G τ win m) := by
  refine ⟨?_,?_,fun ht' => (mixture_gain ht h hz meas _ ht').mono fun _ h' => h'.2⟩
  · exact (mixture_gain ht h hz meas _ positive).mono fun _ h' => by simpa using h'.1
  let c := zoneMass ν T Q / 2
  have hc : 0 < c := half_pos positive
  have hlt : c < zoneMass ν T Q := half_lt_self positive
  have small := mixture_consistency loss (fun _ => rfl) ht (h.mono fun _ ht' => ht'.1) (meas loss)
  have limit : Tendsto (fun m => averageRate ν U T Q G τ loss m / c) atTop (𝓝 0) := by
    simpa only [zero_div] using small.div_const c
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ limit
  filter_upwards [mixture_gain ht h hz meas c hlt] with m hm
  let w := averageRate ν U T Q G τ win m
  let l := averageRate ν U T Q G τ loss m
  have hn : 0 ≤ l := (average_range _ _).1
  have hw : c < w := hm.2
  have sum : 0 < w + l := by linarith
  change ‖w / (w+l) - 1‖ ≤ l / c
  rw [Real.norm_eq_abs, show w / (w+l) - 1 = -(l / (w+l)) by field_simp; ring,
    abs_neg,abs_of_nonneg (div_nonneg hn sum.le)]
  exact div_le_div_of_nonneg_left hn hc (by linarith)

end SparseClades
