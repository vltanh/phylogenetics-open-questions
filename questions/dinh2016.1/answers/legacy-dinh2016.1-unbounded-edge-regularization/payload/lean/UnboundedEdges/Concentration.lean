import UnboundedEdges.Model

noncomputable section
open scoped BigOperators NNReal
open MeasureTheory ProbabilityTheory

namespace UnboundedEdges

theorem grid_cover {E : Type*} {q : ℕ} (hq : 0 < q) {z : E → ℝ}
    (hz : Cube z) : ∃ v : E → Fin (q + 1),
    Cube (gridPoint q v) ∧ ∀ e, |z e - gridPoint q v e| ≤ 1 / (q : ℝ) := by
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  let v : E → Fin (q + 1) := fun e =>
    ⟨⌊(q : ℝ) * z e⌋₊, Nat.lt_succ_iff.mpr (Nat.floor_le_of_le (by nlinarith [(hz e).2]))⟩
  refine ⟨v, ?_, ?_⟩
  · intro e
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) hqr.le
    · apply (div_le_one hqr).mpr
      exact_mod_cast Nat.le_of_lt_succ (v e).isLt
  · intro e
    have hl := Nat.floor_le (mul_nonneg hqr.le (hz e).1)
    have hh := Nat.lt_floor_add_one ((q : ℝ) * z e)
    have hsub : 0 ≤ z e - gridPoint q v e := by
      dsimp [gridPoint, v]; apply sub_nonneg.mpr; exact (div_le_iff₀ hqr).mpr (by nlinarith)
    rw [abs_of_nonneg hsub]
    apply (le_div_iff₀ hqr).mpr
    dsimp [gridPoint, v]
    have hcancel : (⌊(q : ℝ) * z e⌋₊ : ℝ) / q * q = ⌊(q : ℝ) * z e⌋₊ :=
      div_mul_cancel₀ _ hqr.ne'
    nlinarith

lemma empirical_abs {Ω B : Type*} {N : ℕ} (hN : 0 < N)
    (Y : Fin N → Ω → B) {f g : B → ℝ} {b : ℝ} (hfg : ∀ y, |f y - g y| ≤ b) (ω : Ω) :
    |empirical Y f ω - empirical Y g ω| ≤ b := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  calc
    |empirical Y f ω - empirical Y g ω| = |∑ i, (f (Y i ω) - g (Y i ω))| / N := by
      simp [empirical, ← Finset.sum_sub_distrib, ← sub_div, abs_div, abs_of_pos hNr]
    _ ≤ (∑ _ : Fin N, b) / N := div_le_div_of_nonneg_right
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => hfg (Y i ω)))) hNr.le
    _ = b := by simp; field_simp [hNr.ne']

lemma population_abs {Ω B : Type*} [MeasurableSpace Ω]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] {N : ℕ} (hN : 0 < N)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Fin N → Ω → B)
    (hmeas : ∀ i, Measurable (Y i)) {f g : B → ℝ} {b : ℝ} (hfg : ∀ y, |f y - g y| ≤ b) :
    |population μ Y f - population μ Y g| ≤ b := by
  have hint (f : B → ℝ) (i : Fin N) : Integrable (fun ω => f (Y i ω)) μ :=
    Integrable.comp_measurable Integrable.of_finite (hmeas i)
  have hi (i : Fin N) : |(∫ ω, f (Y i ω) ∂μ) - ∫ ω, g (Y i ω) ∂μ| ≤ b := by
    rw [← integral_sub (hint f i) (hint g i)]
    exact abs_integral_le_integral_abs.trans (by
      calc (∫ ω, |f (Y i ω) - g (Y i ω)| ∂μ) ≤ ∫ _ : Ω, b ∂μ :=
             integral_mono ((hint f i).sub (hint g i)).abs (integrable_const _) (fun ω => hfg (Y i ω))
           _ = b := by simp)
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  calc
    |population μ Y f - population μ Y g| =
        |∑ i, ((∫ ω, f (Y i ω) ∂μ) - ∫ ω, g (Y i ω) ∂μ)| / N := by
      simp [population, ← Finset.sum_sub_distrib, ← sub_div, abs_div, abs_of_pos hNr]
    _ ≤ (∑ _ : Fin N, b) / N := div_le_div_of_nonneg_right
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => hi i))) hNr.le
    _ = b := by simp; field_simp [hNr.ne']

/-- Hoeffding for independent finite observations, allowing different site laws. -/
theorem bounded_mean_tail {Ω B : Type*} [MeasurableSpace Ω]
    [Fintype B] [MeasurableSpace B]
    [MeasurableSingletonClass B] {N : ℕ} (hN : 0 < N)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Fin N → Ω → B)
    (hY : iIndepFun Y μ) (hmeas : ∀ i, Measurable (Y i)) (f : B → ℝ) {C ε : ℝ}
    (hC : 0 < C) (hε : 0 ≤ ε) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ C) :
    μ.real {ω | ε < |empirical Y f ω - population μ Y f|} ≤
      2 * Real.exp (-2 * N * ε ^ 2 / C ^ 2) := by
  let X : Fin N → Ω → ℝ := fun i ω => f (Y i ω) - ∫ v, f (Y i v) ∂μ
  let c : ℝ≥0 := (‖C‖₊ / 2) ^ 2
  have hc : (c : ℝ) = C ^ 2 / 4 := by
    dsimp [c]
    push_cast
    rw [abs_of_pos hC]
    ring
  have hX : iIndepFun X μ := hY.comp
    (fun i y => f y - ∫ v, f (Y i v) ∂μ) (fun _ => measurable_of_countable _)
  have hG (i : Fin N) : HasSubgaussianMGF (X i) c μ := by
    simpa [X, c] using hasSubgaussianMGF_of_mem_Icc
      ((measurable_of_countable f).comp (hmeas i)).aemeasurable
      (ae_of_all μ (fun ω => hf (Y i ω)))
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hupper := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hX
    (s := Finset.univ) (fun i _ => hG i) (mul_nonneg hNr.le hε)
  have hneg : iIndepFun (fun i ω => -X i ω) μ :=
    hX.comp (fun _ x => -x) (fun _ => measurable_neg)
  have hlower := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hneg
    (s := Finset.univ) (fun i _ => (hG i).neg) (mul_nonneg hNr.le hε)
  have hexp : Real.exp (-((N : ℝ) * ε) ^ 2 / (2 * ∑ _ : Fin N, (c : ℝ))) =
      Real.exp (-2 * N * ε ^ 2 / C ^ 2) := by
    congr 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc]
    field_simp [hNr.ne', hC.ne']
    <;> ring
  have hid (ω : Ω) : (N : ℝ) * (empirical Y f ω - population μ Y f) = ∑ i, X i ω := by
    simp [empirical, population, X, Finset.sum_sub_distrib]
    field_simp [hNr.ne']
    <;> ring
  have hsub : {ω | ε < |empirical Y f ω - population μ Y f|} ⊆
      {ω | (N : ℝ) * ε ≤ ∑ i, X i ω} ∪ {ω | (N : ℝ) * ε ≤ ∑ i, -X i ω} := by
    intro ω hω
    by_cases hpos : 0 ≤ empirical Y f ω - population μ Y f
    · left
      rw [Set.mem_setOf_eq] at hω ⊢
      rw [abs_of_nonneg hpos] at hω
      nlinarith [hid ω]
    · right
      rw [Set.mem_setOf_eq] at hω ⊢
      rw [abs_of_neg (lt_of_not_ge hpos)] at hω
      rw [Finset.sum_neg_distrib]
      nlinarith [hid ω]
  calc
    μ.real {ω | ε < |empirical Y f ω - population μ Y f|} ≤
        μ.real ({ω | (N : ℝ) * ε ≤ ∑ i, X i ω} ∪ {ω | (N : ℝ) * ε ≤ ∑ i, -X i ω}) :=
      measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ μ.real {ω | (N : ℝ) * ε ≤ ∑ i, X i ω} + μ.real {ω | (N : ℝ) * ε ≤ ∑ i, -X i ω} :=
      measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-2 * N * ε ^ 2 / C ^ 2) := by
      have hu : μ.real {ω | (N : ℝ) * ε ≤ ∑ i, X i ω} ≤ Real.exp (-2 * N * ε ^ 2 / C ^ 2) := by
        simpa only [NNReal.coe_sum, hexp] using hupper
      have hl : μ.real {ω | (N : ℝ) * ε ≤ ∑ i, -X i ω} ≤ Real.exp (-2 * N * ε ^ 2 / C ^ 2) := by
        simpa only [NNReal.coe_sum, hexp] using hlower
      linarith

/-- One actual parameter from each occupied grid cell; empty cells use a fallback.
Representatives never leave the original (possibly noncompact) parameter space. -/
theorem finite_parameter_net {Θ T I : Type*} [Nonempty Θ]
    (topology : Θ → T) (encode : Θ → I → ℝ) (hbox : ∀ θ, Cube (encode θ))
    {q : ℕ} (hq : 0 < q) :
    ∃ net : T × (I → Fin (q + 1)) → Θ, ∀ θ, ∃ v,
      topology (net v) = topology θ ∧ ∀ i, |encode θ i - encode (net v) i| ≤ 2 / (q : ℝ) := by
  classical
  let code : Θ → T × (I → Fin (q + 1)) := fun θ =>
    (topology θ, Classical.choose (grid_cover hq (hbox θ)))
  let net : T × (I → Fin (q + 1)) → Θ := fun v =>
    if h : ∃ θ, code θ = v then Classical.choose h else Classical.choice inferInstance
  refine ⟨net, fun θ => ?_⟩
  have hex : ∃ x, code x = code θ := ⟨θ, rfl⟩
  have hc : code (net (code θ)) = code θ := by
    dsimp [net]; rw [dif_pos hex]; exact Classical.choose_spec hex
  have ht : topology (net (code θ)) = topology θ := congrArg Prod.fst hc
  have hg := congrArg Prod.snd hc
  refine ⟨code θ, ht, fun i => ?_⟩
  have h1 := (Classical.choose_spec (grid_cover hq (hbox θ))).2 i
  have h2 := (Classical.choose_spec (grid_cover hq (hbox (net (code θ))))).2 i
  change |encode θ i - gridPoint q (code θ).2 i| ≤ 1 / (q : ℝ) at h1
  change |encode (net (code θ)) i - gridPoint q (code (net (code θ))).2 i| ≤ 1 / (q : ℝ) at h2
  rw [hg] at h2
  have htri := abs_sub_le (encode θ i) (gridPoint q (code θ).2 i) (encode (net (code θ)) i)
  rw [abs_sub_comm (gridPoint q (code θ).2 i)] at htri
  calc
    _ ≤ _ := htri
    _ ≤ 1 / (q : ℝ) + 1 / (q : ℝ) := add_le_add h1 h2
    _ = 2 / (q : ℝ) := by ring

theorem finite_net_tail {Θ I Ω B : Type*} [Fintype I] [MeasurableSpace Ω]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {N : ℕ} (hN : 0 < N) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Fin N → Ω → B) (hY : iIndepFun Y μ) (hmeas : ∀ i, Measurable (Y i))
    (score : Θ → B → ℝ) (net : I → Θ) {C b ε : ℝ}
    (hC : 0 < C) (hε : 0 ≤ ε) (hrange : ∀ θ y, 0 ≤ score θ y ∧ score θ y ≤ C)
    (hcover : ∀ θ, ∃ i, ∀ y, |score θ y - score (net i) y| ≤ b) :
    μ.real {ω | ∃ θ, ε + 2 * b < |empirical Y (score θ) ω - population μ Y (score θ)|} ≤
      2 * Fintype.card I * Real.exp (-2 * N * ε ^ 2 / C ^ 2) := by
  let ev : I → Set Ω := fun i => {ω | ε < |empirical Y (score (net i)) ω - population μ Y (score (net i))|}
  have hsub : {ω | ∃ θ, ε + 2 * b < |empirical Y (score θ) ω - population μ Y (score θ)|} ⊆ ⋃ i, ev i := by
    rintro ω ⟨θ, hθ⟩
    obtain ⟨i, hi⟩ := hcover θ
    have he := empirical_abs hN Y hi ω
    have hp := population_abs hN μ Y hmeas hi
    have ht1 := abs_sub_le (empirical Y (score θ) ω) (empirical Y (score (net i)) ω) (population μ Y (score θ))
    have ht2 := abs_sub_le (empirical Y (score (net i)) ω) (population μ Y (score (net i))) (population μ Y (score θ))
    rw [abs_sub_comm (population μ Y (score (net i)))] at ht2
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    change ε < |empirical Y (score (net i)) ω - population μ Y (score (net i))|
    change ε + 2 * b < |empirical Y (score θ) ω - population μ Y (score θ)| at hθ
    apply lt_of_not_ge
    intro hle
    apply (not_le_of_gt hθ)
    calc
      _ ≤ _ := ht1
      _ ≤ b + (ε + b) := add_le_add he (ht2.trans (add_le_add hle hp))
      _ = ε + 2 * b := by ring
  have ht (i : I) : μ.real (ev i) ≤ 2 * Real.exp (-2 * N * ε ^ 2 / C ^ 2) :=
    bounded_mean_tail hN μ Y hY hmeas _ hC hε (hrange (net i))
  calc
    μ.real {ω | ∃ θ, ε + 2 * b < |empirical Y (score θ) ω - population μ Y (score θ)|} ≤ μ.real (⋃ i, ev i) := measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ i, μ.real (ev i) := measureReal_iUnion_fintype_le ev
    _ ≤ ∑ _ : I, 2 * Real.exp (-2 * N * ε ^ 2 / C ^ 2) := Finset.sum_le_sum (fun i _ => ht i)
    _ = _ := by simp; ring

/-- Exact calibration of the displayed exponential tail bound. -/
theorem confidence_calibration {V C N δ : ℝ} (hV : 0 < V) (hC : 0 < C)
    (hN : 0 < N) (hδ : 0 < δ) (hδV : δ ≤ V) :
    V * Real.exp (-2 * N * (C * Real.sqrt (Real.log (V / δ) / (2 * N))) ^ 2 / C ^ 2) = δ := by
  have hratio : 0 < V / δ := div_pos hV hδ
  have hlog : 0 ≤ Real.log (V / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδV)
  have hs := Real.sq_sqrt (div_nonneg hlog (by positivity : 0 ≤ 2 * N))
  have hexp : -2 * N * (C * Real.sqrt (Real.log (V / δ) / (2 * N))) ^ 2 / C ^ 2 = -Real.log (V / δ) := by
    rw [mul_pow, hs]
    field_simp [hC.ne', hN.ne']
    <;> ring
  rw [hexp, Real.exp_neg, Real.exp_log hratio]
  field_simp [hV.ne', hδ.ne']

theorem mesh_bias {D s N a q : ℝ} (ha : 0 < a) (hq : 0 < q) (hN : 0 < N)
    (hmesh : 4 * D * s * N ≤ a * q) :
    4 * D * s / (a * q) ≤ 1 / N := by
  apply (div_le_div_iff₀ (mul_pos ha hq) hN).mpr
  simpa using hmesh

/-- The global, upper-cap-free likelihood inequality for equal-input kernels. -/
theorem uniform_tail {S E A T Ω : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [Fintype E] [Fintype A] [Fintype T]
    [MeasurableSpace Ω]
    {N n D q : ℕ} (hN : 0 < N) (hn : 0 < n) (hq : 0 < q)
    (π : Stationary S) {u : ℝ} (hu : 0 < u ∧ u < 1)
    (trees : T → Tree E A) (hnodes : ∀ τ, (trees τ).edges ≤ D)
    (hleaves : ∀ τ, (trees τ).leaves = n)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Fin N → Ω → (A → S))
    (hY : iIndepFun Y μ) (hmeas : ∀ i, Measurable (Y i))
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real (badEvent π u trees μ Y (ε + 2 * D / (floorProb π u n * q))) ≤
      2 * Fintype.card T * (q + 1 : ℝ) ^ Fintype.card E *
        Real.exp (-2 * N * ε ^ 2 / (-Real.log (floorProb π u n)) ^ 2) := by
  classical
  let a := floorProb π u n
  let C := -Real.log a
  let b : ℝ := (D : ℝ) / (a * q)
  have ha : 0 < a := floor_pos π hu.2 n
  have hC : 0 < C := neg_pos.mpr (Real.log_neg ha (floor_lt_one π hu hn))
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  let net : T × (E → Fin (q + 1)) → Set Ω := fun v =>
    {ω | ε < |empirical Y (loss π u (trees v.1) (gridPoint q v.2)) ω -
      population μ Y (loss π u (trees v.1) (gridPoint q v.2))|}
  have hcube (v : E → Fin (q + 1)) : Cube (gridPoint q v) := by
    intro e; constructor
    · exact div_nonneg (Nat.cast_nonneg _) hqr.le
    · apply (div_le_one hqr).mpr; exact_mod_cast Nat.le_of_lt_succ (v e).isLt
  have hsub : badEvent π u trees μ Y (ε + 2 * D / (floorProb π u n * q)) ⊆ ⋃ v, net v := by
    rintro ω ⟨τ, z, hz, hbad⟩
    obtain ⟨v, hv, hzv⟩ := grid_cover hq hz
    have hclose (y : A → S) : |loss π u (trees τ) z y - loss π u (trees τ) (gridPoint q v) y| ≤ b := by
      have h := loss_lipschitz π ⟨hu.1.le, hu.2⟩ hz hv (one_div_nonneg.mpr hqr.le) hzv y (trees τ)
      rw [hleaves] at h
      have hd : ((trees τ).edges : ℝ) ≤ D := by exact_mod_cast hnodes τ
      have hb : (trees τ).edges * (1 / (q : ℝ)) / floorProb π u n ≤ b := by
        change (trees τ).edges * (1 / (q : ℝ)) / a ≤ (D : ℝ) / (a * q)
        rw [mul_one_div, div_div, mul_comm (q : ℝ) a]
        exact div_le_div_of_nonneg_right hd (mul_nonneg ha.le hqr.le)
      exact h.trans hb
    have he := empirical_abs hN Y hclose ω
    have hp := population_abs hN μ Y hmeas hclose
    have htri : |empirical Y (loss π u (trees τ) z) ω - population μ Y (loss π u (trees τ) z)| ≤
        |empirical Y (loss π u (trees τ) (gridPoint q v)) ω -
          population μ Y (loss π u (trees τ) (gridPoint q v))| + 2 * b := by
      have h1 := abs_sub_le (empirical Y (loss π u (trees τ) z) ω)
        (empirical Y (loss π u (trees τ) (gridPoint q v)) ω)
        (population μ Y (loss π u (trees τ) z))
      have h2 := abs_sub_le (empirical Y (loss π u (trees τ) (gridPoint q v)) ω)
        (population μ Y (loss π u (trees τ) (gridPoint q v)))
        (population μ Y (loss π u (trees τ) z))
      rw [abs_sub_comm (population μ Y (loss π u (trees τ) (gridPoint q v)))] at h2
      linarith
    apply Set.mem_iUnion.mpr
    refine ⟨(τ, v), ?_⟩
    change ε < |empirical Y (loss π u (trees τ) (gridPoint q v)) ω -
      population μ Y (loss π u (trees τ) (gridPoint q v))|
    change ε + 2 * D / (floorProb π u n * q) <
      |empirical Y (loss π u (trees τ) z) ω - population μ Y (loss π u (trees τ) z)| at hbad
    have hb : 2 * b = 2 * D / (floorProb π u n * q) := by dsimp [b, a]; ring
    rw [← hb] at hbad
    exact lt_of_not_ge (fun hle => (not_le_of_gt hbad) (htri.trans (add_le_add_left hle _)))
  have hnet (v : T × (E → Fin (q + 1))) : μ.real (net v) ≤ 2 * Real.exp (-2 * N * ε ^ 2 / C ^ 2) := by
    apply bounded_mean_tail hN μ Y hY hmeas _ hC hε
    intro y
    simpa only [hleaves, C, a] using loss_bounds π ⟨hu.1.le, hu.2⟩ (hcube v.2) y (trees v.1)
  calc
    μ.real (badEvent π u trees μ Y (ε + 2 * D / (floorProb π u n * q))) ≤ μ.real (⋃ v, net v) := measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ v, μ.real (net v) := measureReal_iUnion_fintype_le net
    _ ≤ ∑ _ : T × (E → Fin (q + 1)), 2 * Real.exp (-2 * N * ε ^ 2 / C ^ 2) :=
      Finset.sum_le_sum (fun v _ => hnet v)
    _ = _ := by simp [C, a, Fintype.card_fun, Fintype.card_prod]; ring

end UnboundedEdges
