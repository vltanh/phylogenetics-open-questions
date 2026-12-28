module

public import DiscoSmallDuplication.Defs

@[expose] public section

namespace DiscoSmallDuplication

open MeasureTheory

private lemma ratio_majorant (f : ℕ → ℝ) (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1)
    (hf : ∀ n, 0 ≤ f n) (step : ∀ n, f (n + 1) ≤ f n * r) :
    Summable f ∧ ∑' n, f n ≤ f 0 * (1 - r)⁻¹ := by
  have h (n : ℕ) : f n ≤ f 0 * r ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc]
      exact (step n).trans (mul_le_mul_of_nonneg_right ih hr)
  have hs := (hasSum_geometric_of_lt_one hr hr').mul_left (f 0)
  have ht := Summable.of_nonneg_of_le hf h hs.summable
  exact ⟨ht, (ht.tsum_le_tsum h hs.summable).trans_eq hs.tsum_eq⟩

private lemma binomial_ratio (n : ℕ) :
    ((n + 11).choose 7 : ℝ) ≤ ((n + 10).choose 7 : ℝ) * (11 / 4) := by
  have hc := Nat.choose_mul_succ_eq (n + 10) 7
  rw [show n + 10 + 1 = n + 11 by omega, show n + 11 - 7 = n + 4 by omega] at hc
  have hc' : ((n + 10).choose 7 : ℝ) * (n + 11) = ((n + 11).choose 7 : ℝ) * (n + 4) :=
    by exact_mod_cast hc
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (n : ℝ) + 4)
  rw [← hc', mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)

/-- The tail series is indexed by the number of births beyond the first three. -/
theorem terminal_birth_tail (d : ℝ) (hd : 0 < d) (hu : d ≤ 1/1000) :
    let q := 1 - Real.exp (-d)
    let T := fun n : ℕ => ((n + 10).choose 7 : ℝ) * q ^ (n + 3)
    Summable T ∧ Real.exp (-4*d) * (∑' n, T n) < 121 * d ^ 3 := by
  intro q T
  have hq : 0 ≤ q := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hqd : q ≤ d := by unfold q; linarith [Real.add_one_le_exp (-d)]
  have hr : 11 / 4 * q < 1 := by linarith
  have hp (n : ℕ) : 0 ≤ T n := by unfold T; positivity
  have step (n : ℕ) : T (n + 1) ≤ T n * (11 / 4 * q) := by
    unfold T
    rw [show n + 1 + 3 = n + 3 + 1 by omega, pow_succ, show n + 1 + 10 = n + 11 by omega]
    exact (mul_le_mul_of_nonneg_right (binomial_ratio n) (by positivity)).trans_eq (by ring)
  obtain ⟨hs, hb⟩ := ratio_majorant T _ (by positivity) hr hp step
  refine ⟨hs, ?_⟩
  have ht : T 0 = 120 * q ^ 3 := by
    unfold T
    rw [show (0 + 10 : ℕ).choose 7 = 120 by decide]
    norm_num
  calc
    _ ≤ ∑' n, T n := mul_le_of_le_one_left (tsum_nonneg hp)
      (Real.exp_le_one_iff.mpr (by linarith))
    _ ≤ T 0 * (1 - 11 / 4 * q)⁻¹ := hb
    _ < _ := by
      rw [ht, ← div_eq_mul_inv, div_lt_iff₀ (by linarith : 0 < 1 - 11 / 4 * q)]
      calc
        _ ≤ 120 * d ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hqd _) (by norm_num)
        _ < _ := by
          rw [mul_right_comm (121 : ℝ)]
          exact mul_lt_mul_of_pos_right (by linarith) (by positivity)

/-- A geometric count starts at one. The index is the number of additional copies. -/
theorem geometric_copy_moments (u : ℝ) (hp : 0 < u) (hu : u ≤ 1) :
    HasSum (fun k : ℕ => (k + 1 : ℝ) * (u * (1 - u) ^ k)) (1 / u) ∧
    HasSum (fun k : ℕ => (k + 1 : ℝ) ^ 2 * (u * (1 - u) ^ k)) ((2 - u) / u ^ 2) := by
  have hq : ‖1 - u‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu)]
    linarith
  have h₀ := hasSum_geometric_of_norm_lt_one hq
  have h₁ := hasSum_coe_mul_geometric_of_norm_lt_one hq
  have h₂ := hasSum_sq_mul_geometric_of_norm_lt_one hq
  constructor
  · have h := (h₁.add h₀).mul_left u
    rw [show 1 - (1 - u) = u by ring, show u * ((1-u)/u^2 + u⁻¹) = 1/u by
      field_simp; ring] at h
    exact h.congr_fun fun k => by ring
  · have h := ((h₂.add (h₁.mul_left 2)).add h₀).mul_left u
    rw [show 1 - (1 - u) = u by ring,
      show u * ((1-u)*(1+(1-u))/u^3 + 2*((1-u)/u^2) + u⁻¹) = (2-u)/u^2 by
        field_simp; ring] at h
    exact h.congr_fun fun k => by ring

theorem interior_birth_error (d : ℝ) (hd : 0 ≤ d) (hu : d ≤ 1/1000) :
    let x := d ^ 4
    let u := Real.exp (-x)
    1 / 2 ≤ Real.exp (-2 * x) ∧ (2 - u) / u ^ 2 ≤ 1 + 4 * x ∧
    1 - 2 * x ≤ u ^ 2 ∧ Real.exp (4 * d) ≤ 2 ∧
    Real.exp (4 * d) * (((2 - u) / u ^ 2) ^ 2 - u ^ 2) ≤ 22 * x := by
  intro x u
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx' : x ≤ 1/16 := (pow_le_of_le_one hd (by linarith) (by decide : 4 ≠ 0)).trans
    (by linarith)
  have he : u ^ 2 = Real.exp (-2 * x) := by
    unfold u
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hs : 1 - 2 * x ≤ u ^ 2 := by rw [he]; linarith [Real.add_one_le_exp (-2 * x)]
  have hup : 0 < u := Real.exp_pos _
  have hcap : u ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  have hpos : 0 ≤ (2 - u) / u ^ 2 := div_nonneg (by linarith) (sq_nonneg u)
  have hmoment : (2 - u) / u ^ 2 ≤ 1 + 4 * x := by
    rw [div_le_iff₀ (by positivity : 0 < u ^ 2)]
    calc
      _ ≤ 1 + x := by unfold u; linarith [Real.add_one_le_exp (-x)]
      _ ≤ (1 + 4 * x) * (1 - 2 * x) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  have hexp : Real.exp (4 * d) ≤ 2 := by
    refine (Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith : 0 < 1 - 4 * d)]
    linarith
  refine ⟨by linarith, hmoment, hs, hexp, ?_⟩
  calc
    _ ≤ Real.exp (4 * d) * (11 * x) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact (sub_le_sub (pow_le_pow_left₀ hpos hmoment 2) hs).trans (by nlinarith)
    _ ≤ 2 * (11 * x) := mul_le_mul_of_nonneg_right hexp (by positivity)
    _ = _ := by ring

theorem terminal_fifth_moment (d : ℝ) (hd : 0 ≤ d) (hu : d ≤ 1/1000) :
    let u := Real.exp (-(d * (1 + d ^ 3)))
    let f := fun k : ℕ => (k + 1 : ℝ) ^ 5 * (u * (1 - u) ^ k)
    32 * (1 - u) ≤ 1 / 2 ∧ Summable f ∧ ∑' k, f k ≤ 2 := by
  intro u f
  have hp : 0 < u := Real.exp_pos _
  have hcap : u ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hq := sub_nonneg.mpr hcap
  have hq' : 32 * (1 - u) ≤ 1 / 2 := by
    have h3 := pow_le_one₀ hd (by linarith) (n := 3)
    unfold u
    linarith [Real.add_one_le_exp (-(d * (1 + d ^ 3))), mul_le_mul_of_nonneg_left h3 hd]
  have step (k : ℕ) : f (k + 1) ≤ f k * (1 / 2) := by
    unfold f
    rw [pow_succ (1 - u) k]
    calc
      _ ≤ (2 * ((k : ℝ) + 1)) ^ 5 * (u * ((1 - u) ^ k * (1 - u))) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply pow_le_pow_left₀ (by positivity)
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) k]
      _ = ((k : ℝ) + 1) ^ 5 * (u * (1 - u) ^ k) * (32 * (1 - u)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hq' (by positivity)
  have hn (k : ℕ) : 0 ≤ f k := by unfold f; positivity
  obtain ⟨hs, hb⟩ := ratio_majorant f (1 / 2) (by norm_num) (by norm_num) hn step
  refine ⟨hq', hs, hb.trans ?_⟩
  norm_num [f]
  linarith

theorem four_species_fifth (Z : Fin 4 → ℝ) (hn : ∀ i, 0 ≤ Z i) :
    (∑ i, Z i) ^ 5 ≤ 4 ^ 4 * ∑ i, Z i ^ 5 := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg Finset.univ
    (f := Z) (p := 5) (by norm_num) (fun i _ => hn i)
  rw [show (5 : ℝ) - 1 = 4 by norm_num] at h
  simpa only [Real.rpow_ofNat, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] using h

theorem loss_mark_error {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : Fin 4 → Ω → ℝ) (μ : ℝ) (hu : 0 ≤ μ)
    (meas : ∀ i, AEMeasurable (Z i) P) (hn : ∀ i, ∀ᵐ ω ∂P, 0 ≤ Z i ω)
    (hi : ∀ i, Integrable (fun ω => Z i ω ^ 5) P)
    (hZ : ∀ i, (∫ ω, Z i ω ^ 5 ∂P) ≤ 2) :
    let L := fun ω => ∑ i, Z i ω
    Integrable (fun ω => L ω ^ 5) P ∧ (∫ ω, L ω ^ 5 ∂P) ≤ 2048 ∧
      4 * μ * (∫ ω, L ω ^ 5 ∂P) ≤ 8192 * μ := by
  intro L
  have hp : ∀ᵐ ω ∂P, ∀ i, 0 ≤ Z i ω := ae_all_iff.mpr hn
  have hmajor : ∀ᵐ ω ∂P, ‖L ω ^ 5‖ ≤ 4 ^ 4 * ∑ i, Z i ω ^ 5 := by
    filter_upwards [hp] with ω h
    have hL : 0 ≤ L ω := Finset.sum_nonneg (fun i _ => h i)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hL _)]
    exact four_species_fifth _ h
  have hs := integrable_finsetSum Finset.univ (fun i _ => hi i)
  have hm : AEMeasurable L P := Finset.aemeasurable_fun_sum _ (fun i _ => meas i)
  have h := (hs.const_mul (4 ^ 4)).mono' (hm.pow_const 5).aestronglyMeasurable hmajor
  have he : (∫ ω, L ω ^ 5 ∂P) ≤ 2048 := by
    refine (integral_mono_ae h (hs.const_mul (4 ^ 4)) ?_).trans ?_
    · exact hp.mono fun ω hω => four_species_fifth _ hω
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]
    have h8 : (∑ i, ∫ ω, Z i ω ^ 5 ∂P) ≤ 8 := by
      convert (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hZ i)) using 1
      norm_num
    linarith
  exact ⟨h, he, by linarith [mul_le_mul_of_nonneg_left he hu]⟩

theorem conditional_loss_error (Z : Fin 4 → ℝ) (hn : ∀ i, 0 ≤ Z i)
    (μ H : ℝ) (hu : 0 ≤ μ) (hlen : H ≤ 2 * ∑ i, Z i) :
    2 * (∏ i, Z i) * (1 - Real.exp (-(μ * H))) ≤ 4 * μ * (∑ i, Z i) ^ 5 := by
  let L := ∑ i, Z i
  have hL : 0 ≤ L := Finset.sum_nonneg (fun i _ => hn i)
  have hc : (∏ i, Z i) ≤ L ^ 4 := by
    calc
      _ ≤ ∏ _i : Fin 4, L := Finset.prod_le_prod₀ (fun i _ => hn i)
        (fun i hi => Finset.single_le_sum (fun j _ => hn j) hi)
      _ = _ := by simp
  have he : 1 - Real.exp (-(μ * H)) ≤ μ * (2 * L) :=
    (show 1 - Real.exp (-(μ * H)) ≤ μ * H by linarith [Real.add_one_le_exp (-(μ * H))]).trans
      (mul_le_mul_of_nonneg_left hlen hu)
  calc
    _ ≤ 2 * (∏ i, Z i) * (μ * (2 * L)) :=
      mul_le_mul_of_nonneg_left he (mul_nonneg (by norm_num) (Finset.prod_nonneg fun i _ => hn i))
    _ ≤ 2 * L ^ 4 * (μ * (2 * L)) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc (by norm_num)) (by positivity)
    _ = _ := by unfold L; ring

private lemma weighted_convolution (s k : ℕ) :
    (∑ i ∈ Finset.range (s + 1), (s - i + 1) * (i + k).choose k) =
      (s + (k + 2)).choose (k + 2) := by
  induction s with
  | zero => simp
  | succ s ih =>
    calc
      _ = (∑ i ∈ Finset.range (s + 1), (s - i + 1) * (i + k).choose k) +
          ∑ i ∈ Finset.range (s + 1 + 1), (i + k).choose k := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ (f := fun i => (i + k).choose k),
          ← add_assoc, ← Finset.sum_add_distrib]
        congr 1
        · apply Finset.sum_congr rfl
          intro i hi
          rw [show s + 1 - i + 1 = (s - i + 1) + 1 by
            have := Finset.mem_range.mp hi
            omega, add_mul, one_mul]
        · simp
      _ = _ := by
        rw [ih, Nat.sum_range_add_choose, show s + 1 + k + 1 = s + (k + 2) by omega,
          show s + 1 + (k + 2) = s + (k + 2) + 1 by omega, Nat.choose_succ_succ', add_comm]

/-- The successive birth counts are s − a, a − b, b − c, c.
Each allocation is weighted by its product of terminal copy counts. -/
theorem terminal_birth_coefficient (s : ℕ) :
    (∑ a ∈ Finset.range (s + 1), (s - a + 1) *
      ∑ b ∈ Finset.range (a + 1), (a - b + 1) *
        ∑ c ∈ Finset.range (b + 1), (b - c + 1) * (c + 1)) = (s + 7).choose 7 := by
  have h (b : ℕ) :
      (∑ c ∈ Finset.range (b + 1), (b - c + 1) * (c + 1)) = (b + 3).choose 3 := by
    simpa only [Nat.choose_one_right] using weighted_convolution b 1
  simp_rw [h, weighted_convolution _ 3, weighted_convolution _ 5]

private lemma count_expectation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (K : Ω → ℕ) (meas : Measurable K) (p f : ℕ → ℝ)
    (law : ∀ k, P.real {ω | K ω = k} = p k)
    (nonneg : ∀ k, 0 ≤ f k) (sum : Summable (fun k => f k * p k)) :
    Integrable (fun ω => f (K ω)) P ∧
      (∫ ω, f (K ω) ∂P) = ∑' k, f k * p k := by
  have he (k : ℕ) : (P.map K).real {k} = p k := by
    rw [measureReal_def, Measure.map_apply meas (measurableSet_singleton k)]
    exact law k
  have hi : Integrable f (P.map K) := by
    rw [← integrableOn_univ, ← Set.iUnion_of_singleton ℕ]
    apply integrableOn_iUnion_of_summable_integral_norm (fun k => integrableOn_singleton)
    simp_rw [integral_singleton, he, smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (nonneg _)]
    simpa only [mul_comm] using sum
  have hf : Measurable f := Measurable.of_discrete
  refine ⟨hi.comp_measurable meas, ?_⟩
  rw [← integral_map meas.aemeasurable hf.aestronglyMeasurable, integral_countable hi]
  exact tsum_congr fun k => by rw [he, smul_eq_mul, mul_comm]

/-- K counts births in the species branches from the founder to a tip, so the terminal count is K + 1.
The marginal laws suffice even when the paths overlap. -/
theorem geometric_loss_error {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (K : Fin 4 → Ω → ℕ) (H : Ω → ℝ)
    (d μ : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 1/1000) (hu : 0 ≤ μ)
    (meas : ∀ i, Measurable (K i)) (measH : Measurable H)
    (law : ∀ i k, P.real {ω | K i ω = k} =
      Real.exp (-(d * (1 + d ^ 3))) * (1 - Real.exp (-(d * (1 + d ^ 3)))) ^ k)
    (len : ∀ᵐ ω ∂P, 0 ≤ H ω ∧ H ω ≤ 2 * ∑ i, ((K i ω : ℝ) + 1)) :
    let C := fun ω => ∏ i, ((K i ω : ℝ) + 1)
    let B := fun ω => 2 * C ω * (1 - Real.exp (-(μ * H ω)))
    Integrable B P ∧ (∫ ω, B ω ∂P) ≤ 8192 * μ := by
  intro C B
  let Z := fun i ω => (K i ω : ℝ) + 1
  let L := fun ω => ∑ i, Z i ω
  have hm (i) : Measurable (Z i) := by
    have h : Measurable (fun k : ℕ => (k : ℝ) + 1) := Measurable.of_discrete
    exact h.comp (meas i)
  have hn (i ω) : 0 ≤ Z i ω := by unfold Z; positivity
  obtain ⟨_, hs, ht⟩ := terminal_fifth_moment d hd hd'
  have hi (i) := count_expectation P (K i) (meas i) _ (fun k => (k + 1 : ℝ) ^ 5)
    (law i) (fun k => by positivity) hs
  obtain ⟨hiL, _, he⟩ := loss_mark_error P Z μ hu (fun i => (hm i).aemeasurable)
    (fun i => ae_of_all _ (hn i)) (fun i => (hi i).1) (fun i => (hi i).2.trans_le ht)
  have hC : Measurable C := Finset.measurable_fun_prod _ (fun i _ => hm i)
  have hB : Measurable B :=
    (measurable_const.mul hC).mul (measurable_const.sub (measurable_const.mul measH).neg.exp)
  have lower : ∀ᵐ ω ∂P, 0 ≤ B ω := by
    filter_upwards [len] with ω h
    have hp : 0 ≤ C ω := Finset.prod_nonneg fun i _ => hn i ω
    exact mul_nonneg (mul_nonneg (by norm_num) hp)
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hu h.1))))
  have upper : ∀ᵐ ω ∂P, B ω ≤ 4 * μ * L ω ^ 5 :=
    len.mono fun ω h => conditional_loss_error (fun i => Z i ω) (fun i => hn i ω) μ (H ω) hu h.2
  have intB : Integrable B P := by
    apply (hiL.const_mul (4 * μ)).mono' hB.aestronglyMeasurable
    filter_upwards [lower, upper] with ω h h'
    rwa [Real.norm_eq_abs, abs_of_nonneg h]
  refine ⟨intB, (integral_mono_ae intB (hiL.const_mul (4 * μ)) upper).trans ?_⟩
  rw [integral_const_mul]
  exact he

theorem interior_birth_expectation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X Y : Ω → ℕ) (d : ℝ) (hd : 0 ≤ d) (hu : d ≤ 1/1000)
    (measX : Measurable X) (measY : Measurable Y) (indep : ProbabilityTheory.IndepFun X Y P)
    (lawX : ∀ k, P.real {ω | X ω = k} =
      Real.exp (-(d ^ 4)) * (1 - Real.exp (-(d ^ 4))) ^ k)
    (lawY : ∀ k, P.real {ω | Y ω = k} =
      Real.exp (-(d ^ 4)) * (1 - Real.exp (-(d ^ 4))) ^ k) :
    let S := {ω | X ω = 0 ∧ Y ω = 0}
    let F := fun ω => ((X ω : ℝ) + 1) ^ 2 * ((Y ω : ℝ) + 1) ^ 2
    P.real S = Real.exp (-2 * d ^ 4) ∧ Integrable F P ∧
      Real.exp (4 * d) * (∫ ω in Sᶜ, F ω ∂P) ≤ 22 * d ^ 4 := by
  intro S F
  let u := Real.exp (-(d ^ 4))
  let f := fun k : ℕ => ((k : ℝ) + 1) ^ 2
  have hs : MeasurableSet S := (measurableSet_eq_fun measX measurable_const).inter
    (measurableSet_eq_fun measY measurable_const)
  have hp : P.real S = u ^ 2 := by
    change (P (X ⁻¹' {0} ∩ Y ⁻¹' {0})).toReal = u ^ 2
    rw [indep.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton 0)
      (measurableSet_singleton 0), ENNReal.toReal_mul]
    change P.real {ω | X ω = 0} * P.real {ω | Y ω = 0} = _
    rw [lawX 0, lawY 0]
    simp [u, sq]
  have hsum := (geometric_copy_moments u (Real.exp_pos _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))).2
  have hX := count_expectation P X measX _ f lawX (fun k => sq_nonneg _) hsum.summable
  have hY := count_expectation P Y measY _ f lawY (fun k => sq_nonneg _) hsum.summable
  have hf : Measurable f := Measurable.of_discrete
  have hind : ProbabilityTheory.IndepFun (fun ω => f (X ω)) (fun ω => f (Y ω)) P :=
    indep.comp hf hf
  have hi : Integrable F P := hind.integrable_mul hX.1 hY.1
  refine ⟨?_, hi, ?_⟩
  · rw [hp, sq]
    unfold u
    rw [← Real.exp_add]
    congr 1
    ring
  have hfull : (∫ ω, F ω ∂P) = ((2 - u) / u ^ 2) ^ 2 :=
    (hind.integral_fun_mul_eq_mul_integral hX.1.aestronglyMeasurable
      hY.1.aestronglyMeasurable).trans (by rw [hX.2, hY.2, hsum.tsum_eq, sq ((2 - u) / u ^ 2)])
  have hzero : (∫ ω in S, F ω ∂P) = u ^ 2 := by
    have he : Set.EqOn F (fun _ => 1) S := by
      intro ω h
      simp [F, h.1, h.2]
    rw [setIntegral_congr_fun hs he, setIntegral_const, hp, smul_eq_mul, mul_one]
  have he := integral_add_compl hs hi
  rw [hzero, hfull] at he
  rw [show (∫ ω in Sᶜ, F ω ∂P) = ((2 - u) / u ^ 2) ^ 2 - u ^ 2 by linarith]
  exact (interior_birth_error d hd hu).2.2.2.2

end DiscoSmallDuplication
