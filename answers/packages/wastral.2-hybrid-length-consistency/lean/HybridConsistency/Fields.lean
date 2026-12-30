module

public import HybridConsistency.Global

@[expose] public section

namespace HybridConsistency

open MeasureTheory ProbabilityTheory Filter Topology

theorem balanced_path_order (L x y u v a b : ℝ) (A B R : ℝ → ℝ)
    (hA : Monotone A) (hB : Monotone B) (hR : Monotone R)
    (ha : a ≤ x) (hb : b ≤ y) (hu : 0 ≤ u) (hr : 0 ≤ R 0) :
    L + 2*A a + 2*B b + 2*R v ≤
      L + 2*A x + 2*B y + 2*R u + 2*R (u+v) := by
  linarith [hA ha, hB hb, hR hu, hR (show v ≤ u+v by linarith)]

theorem caterpillar_path_order (L x a t v : ℝ) (A B R : ℝ → ℝ)
    (hA : Monotone A) (hB : Monotone B) (ha : a ≤ x)
    (ht : 0 ≤ t) (hb : 0 ≤ B 0) :
    L + 2*A a + 2*R v ≤ L + 2*A x + 2*B t + 2*R v := by
  linarith [hA ha, hB ht]

theorem ordered_weight_means {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s b : Ω → ℝ) (w : Ω → ℝ → ℝ)
    (hs : Integrable (fun x => w x (s x)) μ) (hb : Integrable (fun x => w x (b x)) μ)
    (hw : ∀ᵐ x ∂μ, Antitone (w x)) (hl : ∀ᵐ x ∂μ, s x ≤ b x) :
    (∫ x, w x (b x) ∂μ) ≤ ∫ x, w x (s x) ∂μ := by
  apply integral_mono_ae hb hs
  filter_upwards [hw, hl] with x h k using h k

theorem coupled_contrast (θ S B : ℝ) (hp : 0 < θ) (hu : θ ≤ 1)
    (hb : 0 < B) (hs : B ≤ S) :
    let z := θ*S + (1-θ)*B
    0 < z ∧ θ ≤ θ*S/z ∧ θ*S/z ≤ 1 ∧
    (fun i : Fin 3 => θ*S*mscMasses 1 i + (1-θ)*B*mscMasses 0 i) =
      (fun i => z * mscMasses (θ*S/z) i) := by
  let z := θ*S + (1-θ)*B
  have h0 := mul_nonneg (sub_nonneg.mpr hu) hb.le
  have h1 := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hs)
  have hn : 0 < z := add_pos_of_pos_of_nonneg (mul_pos hp (hb.trans_le hs)) h0
  have hz : z ≤ S := by unfold z; linarith
  refine ⟨hn, (le_div_iff₀ hn).mpr (mul_le_mul_of_nonneg_left hz hp.le),
    (div_le_iff₀ hn).mpr ?_, ?_⟩
  · unfold z
    linarith
  · change (fun i : Fin 3 => θ*S*mscMasses 1 i + (1-θ)*B*mscMasses 0 i) =
      (fun i => z * mscMasses (θ*S/z) i)
    funext i
    fin_cases i <;> simp [mscMasses] <;> field_simp <;> unfold z <;> ring

theorem general_channel_margin {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a p q : Ω → ℝ) (θ η Z : ℝ)
    (hlo : θ ≤ η) (hz : 0 < Z)
    (hc : ∀ᵐ x ∂μ, 0 ≤ a x ∧ a x ≤ 1 ∧ 0 ≤ p x ∧ 0 ≤ q x)
    (hi : Integrable (fun x => channelGap (a x) (p x) (q x) θ) μ)
    (hj : Integrable (fun x => channelGap (a x) (p x) (q x) η) μ) :
    Z * (∫ x, channelGap (a x) (p x) (q x) θ ∂μ) ≤
      ∫ x, Z * channelGap (a x) (p x) (q x) η ∂μ := by
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ hz.le
  apply integral_mono_ae hi hj
  filter_upwards [hc] with x hx using
    gap_mono _ _ _ _ _ hx.1 hx.2.1 hx.2.2.1 hx.2.2.2 hlo

theorem robust_observation_gap (u v x y c d ε : ℝ)
    (hclean : d ≤ u - v) (hprob : 0 ≤ ε)
    (hfaith : 0 ≤ c) (hbad : -1 ≤ x-y)
    (hsmall : ε < c*d) :
    c*v + ε*y < c*u + ε*x := by
  linarith [mul_le_mul_of_nonneg_left hclean hfaith, mul_le_mul_of_nonneg_left hbad hprob]

theorem exchangeable_reset (u v b c r : ℝ) (hc : 0 < c) (h : v < u) :
    c*v + r*b < c*u + r*b := by
  exact add_lt_add_left (mul_lt_mul_of_pos_left h hc) _

theorem coordinate_strong_law {Ω Q T : Type*} [MeasurableSpace Ω] [Fintype Q]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Q → Fin 3 → ℕ → Ω → ℝ)
    (quartets : T → Q → Fin 3) (hinj : Function.Injective quartets) (tree : T)
    (hint : ∀ q i, Integrable (X q i 0) μ)
    (hind : ∀ q i, Pairwise (Function.onFun (fun a b => IndepFun a b μ) (X q i)))
    (hid : ∀ q i n, IdentDistrib (X q i n) (X q i 0) μ μ)
    (hgap : ∀ q i, i ≠ quartets tree q →
      (∫ ω, X q i 0 ω ∂μ) < ∫ ω, X q (quartets tree q) 0 ω ∂μ) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ t : T, t ≠ tree →
      totalScore (fun q i => (∑ l ∈ Finset.range n, X q i l ω) / n) (quartets t) <
      totalScore (fun q i => (∑ l ∈ Finset.range n, X q i l ω) / n) (quartets tree) := by
  have hg : ∀ᵐ ω ∂μ, ∀ q i, Tendsto
      (fun n : ℕ => (∑ l ∈ Finset.range n, X q i l ω) / n)
      atTop (𝓝 (∫ x, X q i 0 x ∂μ)) := by
    apply ae_all_iff.mpr
    intro q
    apply ae_all_iff.mpr
    intro i
    exact strong_law_ae_real (X q i) (hint q i) (hind q i) (hid q i)
  filter_upwards [hg] with ω hω
  have h : ∀ᶠ n : ℕ in atTop, ∀ q i, i ≠ quartets tree q →
      (∑ l ∈ Finset.range n, X q i l ω) / n <
      (∑ l ∈ Finset.range n, X q (quartets tree q) l ω) / n := by
    apply eventually_all.mpr
    intro q
    apply eventually_all.mpr
    intro i
    by_cases he : i = quartets tree q
    · exact Eventually.of_forall fun _ hi => (hi he).elim
    filter_upwards [(hω q i).eventually_lt (hω q (quartets tree q)) (hgap q i he)] with n hn
    exact fun _ => hn
  filter_upwards [h] with n hn
  exact fun t ht => finite_tree_family_optimal quartets hinj _ tree t hn ht

theorem rate_calibration (f : ℝ) (hf : 0 < f) (hu : f ≤ 1/16) :
    let r := 1 + f / (2*(1-f))
    1 ≤ r ∧ (1-f)*r + f*(1/2) = 1 ∧
    (1-f)*(r-1)^2 + f*(1/2-1)^2 = f/(4*(1-f)) ∧
    f/(4*(1-f)) < f/2 ∧
    0 < (1-f)*mscContrast f - 4*f/9 := by
  have h : 0 < 1-f := by linarith
  have hc : f/2 ≤ mscContrast f := by
    have hl : Real.exp (-f) ≤ 1/(1+f) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp f])
    have he : 1/(1+f) ≤ 1-f/2 := by
      rw [div_le_iff₀ (by positivity : 0 < 1 + f)]
      nlinarith
    unfold mscContrast
    linarith
  dsimp
  refine ⟨le_add_of_nonneg_right (by positivity), ?_, ?_, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring
  · rw [div_lt_iff₀ (by positivity : 0 < 4 * (1 - f))]
    nlinarith
  · nlinarith [mul_le_mul_of_nonneg_left hc h.le]

theorem weighted_rate_reversal (f r : ℝ) (hf : 0 < f) (hu : f ≤ 1/16) (hr : 1 ≤ r) :
    (1-f) * (Real.exp (-4*r) * signalMass (1+2*r) (Real.exp (-(1+2*r)*f))) <
    f * (4/9 * Real.exp (-2) * totalMass 2 (Real.exp (-2*f))) := by
  let k := 1 + 2*r
  have hk : 3 ≤ k := by unfold k; linarith
  have hkp : 0 < k := by linarith
  have ha : signalMass k (Real.exp (-k*f)) ≤ f/3 := by
    have ht : 1 - Real.exp (-k*f) ≤ k*f := by linarith [Real.add_one_le_exp (-k*f)]
    unfold signalMass
    rw [div_le_iff₀ (by positivity : 0 < k^2)]
    nlinarith [mul_nonneg (mul_pos hkp hf).le (sub_nonneg.mpr hk)]
  have he : Real.exp (-4*r) ≤ Real.exp (-2) / 3 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 3)]
    calc
      _ ≤ Real.exp (-4*r) * Real.exp 2 :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 2]) (Real.exp_pos _).le
      _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith
  have hl : 21/64 ≤ totalMass 2 (Real.exp (-2*f)) := by
    have h1 := Real.exp_le_one_iff.mpr (show -2*f ≤ 0 by linarith)
    unfold totalMass signalMass discordantMass
    linarith [Real.add_one_le_exp (-2*f)]
  calc
    _ ≤ (1-f) * (Real.exp (-4*r) * (f/3)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le) (by linarith)
    _ ≤ 1 * (Real.exp (-2) / 3 * (f/3)) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right he (by positivity))
        (by positivity) (by norm_num)
    _ < f * (4/9 * Real.exp (-2) * (21/64)) := by
      linarith [mul_pos hf (Real.exp_pos (-2))]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl (by positivity)) hf.le

theorem rate_gap_formulas (f θ k z g u v : ℝ) :
    let m := masses k z g
    let b := masses 2 u v
    let P := fun i => (1-f) * calibratedScore (mscMasses θ) 1 biasVector i +
      f * calibratedScore (mscMasses θ) 0 biasVector i
    let H := fun i => (1-f) * calibratedScore m 1 biasVector i +
      f * calibratedScore b 0 biasVector i
    P 0 - P 1 = (1-f)*θ - 4*f/9 ∧
    P 0 - P 2 = (1-f)*θ - f/9 ∧
    H 0 - H 1 = (1-f)*(g * signalMass k z) - f*(4/9*v*totalMass 2 u) ∧
    H 1 - H 2 = f*(1/3*v*totalMass 2 u) ∧
    (1/9)*θ*(3+2*1)*((1-f)^2+f*(1-f)) +
      (2/9)*(3-1)*θ*(1-f) - (4/9)*(1-(1-f))*1 = P 0 - P 1 := by
  simp [calibratedScore, channel, biasVector, masses, totalMass, mscMasses, Fin.sum_univ_succ]
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem variable_rate_margin {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a p q : Ω → ℝ) (θ S B : ℝ)
    (hp : 0 < θ) (hu : θ ≤ 1) (hb : 0 < B) (hs : B ≤ S)
    (hc : ∀ᵐ x ∂μ, 0 ≤ a x ∧ a x ≤ 1 ∧ 0 ≤ p x ∧ 0 ≤ q x)
    (hi : ∀ η ∈ Set.Icc θ 1, Integrable (fun x => channelGap (a x) (p x) (q x) η) μ)
    (hgood : 0 < ∫ x, channelGap (a x) (p x) (q x) θ ∂μ) :
    let z := θ*S + (1-θ)*B
    0 < ∫ x, z * channelGap (a x) (p x) (q x) (θ*S/z) ∂μ := by
  obtain ⟨hz,ht,hle,_⟩ := coupled_contrast θ S B hp hu hb hs
  exact (mul_pos hz hgood).trans_le (general_channel_margin μ a p q θ _ _ ht hz hc
    (hi θ ⟨le_rfl,hu⟩) (hi _ ⟨ht,hle⟩))

theorem coherent_observation_gap {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a b : Ω → ℝ) (swap : Ω ≃ᵐ Ω)
    (hs : MeasurePreserving swap μ μ)
    (hi : ∀ᵐ x ∂μ, b x = a (swap x))
    (c r ε θ S B x y : ℝ) (hc : 0 ≤ c) (he : 0 ≤ ε)
    (hb : -1 ≤ x-y) (hd : ε < c*(θ*S)) :
    c*((1-θ)*B/3) + r*(∫ t, b t ∂μ) + ε*y <
      c*(θ*S + (1-θ)*B/3) + r*(∫ t, a t ∂μ) + ε*x := by
  rw [integral_congr_ae hi, hs.integral_comp' a]
  have h := robust_observation_gap (θ*S+(1-θ)*B/3) ((1-θ)*B/3)
    x y c (θ*S) ε (by linarith) he hc hb hd
  linarith

theorem balanced_double_order (L x y u v a b : ℝ) (A B R : ℝ → ℝ)
    (hA : Monotone A) (hB : Monotone B) (hR : Monotone R)
    (ha : a ≤ x) (hb : b ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : 0 ≤ R 0) :
    L + 2*A a + 2*B b ≤ L + 2*A x + 2*B y + 2*R u + 2*R (u+v) := by
  linarith [hA ha, hB hb, hR hu, hR (add_nonneg hu hv)]

end HybridConsistency
