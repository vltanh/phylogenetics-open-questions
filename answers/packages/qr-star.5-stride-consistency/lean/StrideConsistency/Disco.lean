module
public import StrideConsistency.Quintets
public import StrideConsistency.Founders

@[expose] public section
open Classical Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology ProbabilityTheory ENNReal

namespace StrideConsistency

theorem qr_envelope {p : Fin 7} {A G ε : ℝ} {x : Fin 15 → ℝ}
    (hg : A - ε ≤ G) (ha : G ≤ A)
    (hx : ∀ i, G * qrUnits p i / 90 ≤ x i ∧ x i ≤ G * qrUnits p i / 90 + (A-G)) :
    qrNear p A ε x := by
  intro i
  have hle : qrUnits p i ≤ 90 := (qr_profile_total p) ▸
    Finset.single_le_sum (f := qrUnits p) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  have hu : (qrUnits p i : ℝ) ≤ 90 := by exact_mod_cast hle
  have hl := mul_nonneg (sub_nonneg.mpr ha) (Nat.cast_nonneg (α := ℝ) (qrUnits p i))
  have hh := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ha)
  exact abs_le.mpr ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩

theorem qr_product {A B G H u v : ℝ}
    (ha : 0 ≤ A) (hu : 0 ≤ u)
    (hg : A * (1-u) ≤ G) (hh : B * (1-v) ≤ H) (hh' : 0 ≤ H) (hhb : H ≤ B) :
    A * B * (1-u-v) ≤ G * H := by
  linarith [mul_le_mul_of_nonneg_right hg hh', mul_le_mul_of_nonneg_left hh ha,
    mul_le_mul_of_nonneg_left hhb (mul_nonneg ha hu)]

theorem qr_normalized {x : Fin 15 → ℝ} (h : ∑ i, x i ≠ 0) :
    ContinuousAt (fun y : Fin 15 → ℝ => fun i => y i / ∑ j, y j) x := by
  apply continuousAt_pi.mpr
  intro i
  exact (continuous_apply i).continuousAt.div (continuous_finsetSum _ (fun j _ =>
    continuous_apply j)).continuousAt h

theorem qr_separation {κ : Type*} [Fintype κ] (s t : κ → Fin 3)
    (w v : κ → QRPair → ℝ) (x y : κ → Fin 15 → ℝ)
    (p : κ → Fin 7) (A : κ → ℝ) {ε : ℝ}
    (he : 0 ≤ ε) (ha : ∀ q, 0 ≤ A q)
    (hw : ∀ q, qrWeights (s q) (w q)) (hv : ∀ q, qrWeights (t q) (v q))
    (ht : ∀ q, qrTrue (s q) (p q)) (hm : ∀ q, qrNear (p q) (A q) ε (x q))
    (q : κ) (r : Fin 7) (hr : qrWrong (t q) r) (hn : qrNear r (A q) ε (y q))
    (gap : (Fintype.card κ : ℝ) * (900 * ε) < (A q / 18 - 2*ε) / 8) :
    (∑ i, qrCost (s i) (w i) (x i)) < ∑ i, qrCost (t i) (v i) (y i) := by
  calc
    _ ≤ ∑ _ : κ, 900 * ε := Finset.sum_le_sum fun i _ =>
      qr_upper (ha i) he (ht i) (hw i) (hm i)
    _ = (Fintype.card κ : ℝ) * (900 * ε) := by simp
    _ < _ := gap
    _ ≤ qrCost (t q) (v q) (y q) := qr_lower (ha q) hr (hv q) hn
    _ ≤ _ := Finset.single_le_sum (f := fun i => qrCost (t i) (v i) (y i))
      (fun i _ => qr_nonnegative (hv i) _) (Finset.mem_univ q)

theorem qr_beaten {κ : Type*} [Fintype κ] (x y z : κ → ℝ)
    (h : ∀ i, y i + z i ≤ 2 * x i) (q : κ) (hq : y q + z q < 2 * x q) :
    (∑ i, y i) < (∑ i, x i) ∨ (∑ i, z i) < ∑ i, x i := by
  have hs : (∑ i, (y i + z i)) < ∑ i, 2 * x i :=
    Finset.sum_lt_sum (fun i _ => h i) ⟨q, Finset.mem_univ q, hq⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  by_contra! hn
  linarith [hn.1,hn.2]

theorem qr_rescale {p : Fin 7} {A G T η : ℝ} {x : Fin 15 → ℝ}
    (he : η ≤ 1) (ht : 0 < T) (ha : T ≤ A)
    (hg : A * (1-η) ≤ G) (hu : G ≤ T)
    (hx : ∀ i, G * qrUnits p i / 90 ≤ x i ∧ x i ≤ G * qrUnits p i / 90 + (T-G)) :
    qrNear p 1 η (fun i => x i / T) := by
  apply qr_envelope (G := G/T)
  · exact (le_div_iff₀ ht).mpr (by nlinarith [mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr he)])
  · exact (div_le_one ht).mpr hu
  · intro i
    constructor
    · convert div_le_div_of_nonneg_right (hx i).1 ht.le using 1
      ring
    · convert div_le_div_of_nonneg_right (hx i).2 ht.le using 1
      field_simp

theorem qr_rate_gap (K : ℕ) {η D A : ℝ}
    (hd : 0 < D) (ha : D ≤ A)
    (h : η * (108 * (7200 * (K:ℝ) + 2)) < 1) :
    (K:ℝ) * (900 * (6*η*D)) < (A/18 - 2*(6*η*D))/8 := by
  linarith [mul_lt_mul_of_pos_right h hd]

theorem qr_eventual_unique {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    (μ : Measure Ω) (X : ι → κ → Fin 15 → ℕ → Ω → ℝ)
    (M : ι → κ → Fin 15 → ℝ)
    (f : (Fin 15 → ℝ) → Fin 15 → ℝ)
    (s : ι → κ → Fin 3) (w : ι → κ → QRPair → ℝ) (truth : ι)
    (p : κ → Fin 7) (A : κ → ℝ) {δ ε : ℝ}
    (he : 0 ≤ ε) (hd : δ < ε) (ha : ∀ q, 0 ≤ A q)
    (hw : ∀ e q, qrWeights (s e q) (w e q))
    (hint : ∀ e q i, Integrable (X e q i 0) μ)
    (hind : ∀ e q i, Pairwise (fun j k => IndepFun (X e q i j) (X e q i k) μ))
    (hid : ∀ e q i j, IdentDistrib (X e q i j) (X e q i 0) μ μ)
    (hmean : ∀ e q i, M e q i = ∫ ω, X e q i 0 ω ∂μ)
    (hf : ∀ e q, ContinuousAt f (M e q))
    (ht : ∀ q, qrTrue (s truth q) (p q))
    (hm : ∀ q, qrNear (p q) (A q) δ (f (M truth q)))
    (witness : ∀ e, e ≠ truth → ∃ q r, qrWrong (s e q) r ∧
      qrNear r (A q) δ (f (M e q)) ∧
      (Fintype.card κ : ℝ) * (900 * ε) < (A q / 18 - 2*ε) / 8) :
    ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, ∀ e, e ≠ truth →
      (∑ q, qrCost (s truth q) (w truth q) (f (qrMean (X truth q) m ω))) <
        ∑ q, qrCost (s e q) (w e q) (f (qrMean (X e q) m ω)) := by
  have laws : ∀ᵐ ω ∂μ, ∀ e q i,
      Tendsto (fun m => qrMean (X e q) m ω i) atTop (𝓝 (M e q i)) := by
    simp only [ae_all_iff]
    intro e q i
    rw [hmean]
    exact strong_law_ae_real (X e q i) (hint e q i) (hind e q i) (hid e q i)
  filter_upwards [laws] with ω hω
  have close : ∀ᶠ m in atTop, ∀ e q i,
      |f (qrMean (X e q) m ω) i - f (M e q) i| < ε - δ := by
    simp only [Filter.eventually_all]
    intro e q i
    have hlim : Tendsto (fun m => qrMean (X e q) m ω) atTop (𝓝 (M e q)) :=
      tendsto_pi_nhds.mpr (hω e q)
    have lim : Tendsto (fun m => f (qrMean (X e q) m ω)) atTop (𝓝 (f (M e q))) :=
      (hf e q).tendsto.comp hlim
    simpa only [Real.dist_eq] using
      (Metric.tendsto_nhds.mp (tendsto_pi_nhds.mp lim i) _ (sub_pos.mpr hd))
  filter_upwards [close] with m hclose
  have hnear : ∀ e q r, qrNear r (A q) δ (f (M e q)) →
      qrNear r (A q) ε (f (qrMean (X e q) m ω)) := by
    intro e q r h i
    refine (abs_sub_le _ (f (M e q) i) _).trans ?_
    linarith [hclose e q i, h i]
  intro e hne
  obtain ⟨q,r,hr,hn,gap⟩ := witness e hne
  exact qr_separation (s truth) (s e) (w truth) (w e) _ _ p A he ha (hw truth) (hw e) ht
    (fun i => hnear truth i _ (hm i)) q r hr (hnear e q _ hn) gap

end StrideConsistency
