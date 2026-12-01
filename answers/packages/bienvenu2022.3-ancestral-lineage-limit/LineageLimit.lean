import UniformGamma
import Frontier

namespace AncestralLineages
open Filter Set Topology
open scoped BigOperators

noncomputable def cutoff (M : ℝ) (n : ℕ) := ⌈M*Real.sqrt n⌉₊
noncomputable def birth (u : ℝ) (n : ℕ) := ⌈(n:ℝ)*u⌉₊
noncomputable def transformed (M e : ℝ) : ℝ := M*e/(M^2+e)
noncomputable def inverseLevel (M w : ℝ) : ℝ := M^2*w/(M-w)

theorem transform_range {M e : ℝ} (hM : 0<M) (he : 0<e) :
    0 < transformed M e ∧ transformed M e < M := by
  unfold transformed
  constructor
  · positivity
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith [sq_pos_of_pos hM, mul_pos hM (sq_pos_of_pos hM)]

theorem transformed_exceeds {M e w : ℝ} (hM : 0<M) (he : 0≤e) (hw : w<M) :
    w < transformed M e ↔ inverseLevel M w < e := by
  unfold transformed inverseLevel
  rw [lt_div_iff₀ (by positivity), div_lt_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

/-- Janson (2024), (10.11) and (3.11), in its survival-function form.
Thresholds may vary toward an interior threshold because the limiting law is continuous.
The two recursions on the finite parent tables coincide by distinct_frontier. -/
def JansonCutTail : Prop :=
  ∀ (j m : ℕ → ℕ) (z : ℕ → ℝ) (μ w : ℝ),
    Tendsto j atTop atTop →
    Tendsto (fun n => (m n:ℝ)/Real.sqrt (j n)) atTop (𝓝 μ) →
    Tendsto z atTop (𝓝 w) → 0 < w → w < μ →
    Tendsto (fun n => tailProb (j n) (m n) (Real.sqrt (j n)) (z n))
      atTop (𝓝 (gammaTail (inverseLevel μ w)))

theorem birth_atTop {u : ℝ} (hu : 0<u) : Tendsto (birth u) atTop atTop :=
  tendsto_nat_ceil_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hu)

theorem birth_ratio {u : ℝ} (hu : 0≤u) :
    Tendsto (fun n : ℕ => (birth u n:ℝ)/n) atTop (𝓝 u) := by
  simpa only [Function.comp_def,birth,mul_comm u] using
    (tendsto_nat_ceil_mul_div_atTop hu).comp (tendsto_natCast_atTop_atTop (R := ℝ))

theorem cutoff_ratio {M : ℝ} (hM : 0≤M) :
    Tendsto (fun n : ℕ => (cutoff M n:ℝ)/Real.sqrt n) atTop (𝓝 M) := by
  have ht : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := by
    simpa only [Function.comp_def,Real.sqrt_eq_rpow] using
      (tendsto_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).comp tendsto_natCast_atTop_atTop
  exact (tendsto_nat_ceil_mul_div_atTop hM).comp ht

theorem rescale_tail (j m : ℕ) (a b w : ℝ) (ha : 0<a) (hb : 0<b) :
    tailProb j m a (w*b/a) = tailProb j m b w := by
  unfold tailProb
  congr 3
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [div_lt_div_iff_of_pos_right ha,lt_div_iff₀ hb]

theorem fixed_birth_limit (source : JansonCutTail) {M w u : ℝ}
    (hM : 0<M) (hw : 0<w) (hwM : w<M) (hu : 0<u) :
    Tendsto (fun n : ℕ => tailProb (birth u n) (cutoff M n) (Real.sqrt n) w)
      atTop (𝓝 (gammaTail (inverseLevel M w/u))) := by
  have hs : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hr : Tendsto (fun n : ℕ => Real.sqrt (birth u n)/Real.sqrt n) atTop (𝓝 (Real.sqrt u)) := by
    exact (birth_ratio hu.le).sqrt.congr (fun n => Real.sqrt_div (by positivity) _)
  have hm : Tendsto (fun n : ℕ => (cutoff M n:ℝ)/Real.sqrt (birth u n)) atTop (𝓝 (M/Real.sqrt u)) := by
    apply ((cutoff_ratio hM.le).div hr hs.ne').congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hsn : Real.sqrt (n:ℝ) ≠ 0 := by positivity
    dsimp
    field_simp [hsn]
  have hz : Tendsto (fun n : ℕ => w*Real.sqrt n/Real.sqrt (birth u n)) atTop (𝓝 (w/Real.sqrt u)) := by
    apply (tendsto_const_nhds.div hr hs.ne').congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp
    rw [div_div_eq_mul_div]
  have H := source (birth u) (cutoff M) _ _ _ (birth_atTop hu) hm hz (div_pos hw hs)
       ((div_lt_div_iff_of_pos_right hs).mpr hwM)
  have hi : inverseLevel (M/Real.sqrt u) (w/Real.sqrt u) = inverseLevel M w/u := by
    unfold inverseLevel
    have hdiff : M/Real.sqrt u-w/Real.sqrt u = (M-w)/Real.sqrt u := by ring
    rw [hdiff,← Real.sq_sqrt hu.le]
    field_simp [hs.ne',sub_ne_zero.mpr hwM.ne']; ring
  rw [hi] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hj : 0 < birth u n := Nat.ceil_pos.mpr (mul_pos hn' hu)
  exact rescale_tail _ _ _ _ _ (Real.sqrt_pos.mpr (by exact_mod_cast hj)) (Real.sqrt_pos.mpr hn')

noncomputable def uniformLeafTail (n : ℕ) (M w : ℝ) : ℝ :=
  (∑ j ∈ Finset.range n, tailProb (j+1) (cutoff M n) (Real.sqrt n) w)/(n:ℝ)

/-- At every interior threshold, the tail tends to the explicit exponential survival. -/
theorem uniform_leaf_limit (source : JansonCutTail) {M w : ℝ}
    (hM : 0<M) (hw : 0<w) (hwM : w<M) :
    Tendsto (fun n => uniformLeafTail n M w) atTop (𝓝 (Real.exp (-inverseLevel M w))) := by
  apply mixing_limit _ (div_nonneg (mul_nonneg (sq_nonneg M) hw.le) (sub_nonneg.mpr hwM.le))
    (fun n j => tailProb j (cutoff M n) (Real.sqrt n) w) (fun n j => tailProb_mem _ _ _ _)
  exact fun u hu => fixed_birth_limit source hM hw hwM hu.1

theorem uniformLeafTail_mono (n : ℕ) (M : ℝ) : Antitone (uniformLeafTail n M) := by
  intro x y hxy
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro j _
  unfold tailProb
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro p hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxy.trans_lt (Finset.mem_filter.mp hp).2⟩

theorem uniformLeafTail_bounds (n : ℕ) (M w : ℝ) :
    0 ≤ uniformLeafTail n M w ∧ uniformLeafTail n M w ≤ 1 := by
  unfold uniformLeafTail
  constructor
  · exact div_nonneg (Finset.sum_nonneg (fun i _ => (tailProb_mem _ _ _ _).1)) (by positivity)
  · by_cases hn : n=0
    · simp [hn]
    · apply (div_le_one (by positivity : (0:ℝ)<n)).mpr
      calc _ ≤ ∑ _j ∈ Finset.range n, (1:ℝ) := Finset.sum_le_sum (fun _ _ => (tailProb_mem _ _ _ _).2)
           _ = _ := by simp

theorem inverse_transform {M e : ℝ} (hM : 0<M) (he : 0<e) :
    inverseLevel M (transformed M e) = e := by
  have hd : M^2+e ≠ 0 := by positivity
  have h := (transform_range hM he).2.ne'
  unfold inverseLevel
  field_simp [sub_ne_zero.mpr h]
  unfold transformed
  field_simp [hd]; ring

theorem interior_quantile {M p : ℝ} (hM : 0<M) (h0 : 0<p) (h1 : p<1) :
    ∃ w, 0<w ∧ w<M ∧ Real.exp (-inverseLevel M w)=p := by
  let e := -Real.log p
  have he : 0<e := neg_pos.mpr (Real.log_neg h0 h1)
  obtain ⟨hw0,hw1⟩ := transform_range hM he
  exact ⟨transformed M e,hw0,hw1,by rw [inverse_transform hM he]; simp [e,Real.exp_log h0]⟩

noncomputable def limitSurvival (M w : ℝ) : ℝ :=
  if w≤0 then 1 else if w<M then Real.exp (-inverseLevel M w) else 0

/-- The BLS finite model converges at every real survival threshold, including
the two endpoints. The only imported probabilistic assertion is JansonCutTail. -/
theorem distribution_limit (source : JansonCutTail) {M : ℝ} (hM : 0<M) (w : ℝ) :
    Tendsto (fun n => uniformLeafTail n M w) atTop (𝓝 (limitSurvival M w)) := by
  by_cases hw : w≤0
  · simp only [limitSurvival,if_pos hw]
    apply tendsto_order.mpr
    constructor
    · intro a ha
      let p := (max 0 a+1)/2
      have p0 : 0<p := by dsimp [p]; linarith [le_max_left (0:ℝ) a]
      have hm : max 0 a < 1 := max_lt zero_lt_one ha
      have p1 : p<1 := by dsimp [p]; linarith
      have pa : a<p := by dsimp [p]; linarith [le_max_right (0:ℝ) a]
      obtain ⟨v,v0,v1,hv⟩ := interior_quantile hM p0 p1
      have h := uniform_leaf_limit source hM v0 v1
      rw [hv] at h
      filter_upwards [(tendsto_order.mp h).1 a pa] with n hn
      exact hn.trans_le (uniformLeafTail_mono n M (hw.trans v0.le))
    · exact fun a ha => Eventually.of_forall (fun n => (uniformLeafTail_bounds n M w).2.trans_lt ha)
  · by_cases hwM : w<M
    · simpa [limitSurvival,hw,hwM] using uniform_leaf_limit source hM (lt_of_not_ge hw) hwM
    · simp only [limitSurvival,if_neg hw,if_neg hwM]
      apply tendsto_order.mpr
      constructor
      · exact fun a ha => Eventually.of_forall (fun n => ha.trans_le (uniformLeafTail_bounds n M w).1)
      · intro a ha
        let p := min 1 a/2
        have hm : 0 < min 1 a := lt_min zero_lt_one ha
        have p0 : 0<p := by dsimp [p]; linarith
        have p1 : p<1 := by dsimp [p]; linarith [min_le_left (1:ℝ) a]
        have pa : p<a := by dsimp [p]; linarith [min_le_right (1:ℝ) a]
        obtain ⟨v,v0,v1,hv⟩ := interior_quantile hM p0 p1
        have h := uniform_leaf_limit source hM v0 v1
        rw [hv] at h
        filter_upwards [(tendsto_order.mp h).2 a pa] with n hn
        exact (uniformLeafTail_mono n M (v1.le.trans (le_of_not_gt hwM))).trans_lt hn

end AncestralLineages
