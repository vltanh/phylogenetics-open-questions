import IndelProfile.Homogeneity

namespace IndelProfile
open Filter Set
open scoped Topology

/-- Every finite positive TKF91 indel-time point corresponds to 0<u<1. -/
theorem decay_bounds {rho b : ℝ} (hr : 0 < rho) (hr1 : rho < 1)
    (hb : 0 < b) (hbr : b < rho) :
    0 < decay rho b ∧ decay rho b < 1 := by
  have hb1 : b < 1 := hbr.trans hr1
  have hd : 0 < rho * (1 - b) := mul_pos hr (sub_pos.mpr hb1)
  constructor
  · exact div_pos (sub_pos.mpr hbr) hd
  · apply (div_lt_one hd).2
    nlinarith [mul_pos hb (sub_pos.mpr hr1)]

theorem survival_pos (rho b : ℝ) : 0 < survival rho b := Real.exp_pos _

theorem contrastCap_pos {rho b : ℝ} (hr : 0 < rho) (hb1 : b < 1) :
    0 < contrastCap rho b :=
  mul_pos (mul_pos hr (survival_pos rho b)) (sub_pos.mpr hb1)

/-- Inverse physical indel time: mu*t=-log(u)/(1-rho)>0. -/
theorem physical_time_pos {rho b : ℝ} (hr : 0 < rho) (hr1 : rho < 1)
    (hb : 0 < b) (hbr : b < rho) :
    0 < -Real.log (decay rho b) / (1 - rho) := by
  obtain ⟨hu0, hu1⟩ := decay_bounds hr hr1 hb hbr
  exact div_pos (neg_pos.mpr (Real.log_neg hu0 hu1)) (sub_pos.mpr hr1)

/-- The scaling point is continuous at the original parameter. -/
theorem scalePoint_continuous {rho b c : ℝ} (hb1 : b < 1) :
    ContinuousAt (scalePoint rho b c) 1 := by
  have hd : 1 - (1 : ℝ) * b ≠ 0 := by linarith
  unfold scalePoint scaledRho
  fun_prop

/-- Physical interior inequalities persist along the exact scaling curve. -/
theorem scalePoint_eventually_feasible {rho b c : ℝ}
    (h : Admissible rho b c) :
    ∀ᶠ s in 𝓝 (1 : ℝ), scalePoint rho b c s ∈ feasible := by
  rcases h with ⟨hr0, hr1, hb0, hbr, hc0, hcc⟩
  have hb1 : b < 1 := hbr.trans hr1
  have hne : b ≠ 1 := ne_of_lt hb1
  have hval := scalePoint_one rho b c hne
  have ht := scalePoint_continuous (rho := rho) (b := b) (c := c) hb1
  have hr : ContinuousAt (fun s => (scalePoint rho b c s).1) 1 := ht.fst
  have hb : ContinuousAt (fun s => (scalePoint rho b c s).2.1) 1 := ht.snd.fst
  have hc : ContinuousAt (fun s => (scalePoint rho b c s).2.2) 1 := ht.snd.snd
  have hu0 : 0 < decay rho b := (decay_bounds hr0 hr1 hb0 hbr).1
  have hden : rho * (1 - b) ≠ 0 := mul_ne_zero (ne_of_gt hr0) (by linarith)
  have hu : ContinuousAt
      (fun s => decay (scalePoint rho b c s).1 (scalePoint rho b c s).2.1) 1 := by
    dsimp [decay]
    exact (hr.sub hb).div (hr.mul (continuousAt_const.sub hb))
      (by simpa only [hval] using hden)
  have hp : ContinuousAt
      (fun s => survival (scalePoint rho b c s).1 (scalePoint rho b c s).2.1) 1 := by
    dsimp [survival]
    apply ContinuousAt.rexp
    exact (hu.log (by simpa only [hval] using ne_of_gt hu0)).div
      (continuousAt_const.sub hr) (by simpa only [hval] using (show 1 - rho ≠ 0 by linarith))
  have hcap : ContinuousAt
      (fun s => contrastCap (scalePoint rho b c s).1 (scalePoint rho b c s).2.1) 1 :=
    (hr.mul hp).mul (continuousAt_const.sub hb)
  have h1 := continuousAt_const.eventually_lt hr (by simpa only [hval] using hr0)
  have h2 := hr.eventually_lt continuousAt_const (by simpa only [hval] using hr1)
  have h3 := continuousAt_const.eventually_lt hb (by simpa only [hval] using hb0)
  have h4 := hb.eventually_lt hr (by simpa only [hval] using hbr)
  have h5 := continuousAt_const.eventually_lt hc (by simpa only [hval] using hc0)
  have h6 := hc.eventually_lt hcap (by simpa only [hval] using hcc)
  filter_upwards [h1, h2, h3, h4, h5, h6] with s h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- The all-length interior theorem: the common length rule is forced at every
positive-likelihood local maximum with a free interior substitution contrast. -/
theorem interior_local_max_ratio {α : Type*} (R : α → α → ℝ) (x y : List α)
    {rho b c : ℝ} (h : Admissible rho b c)
    (hL : likelihood R x y rho b c ≠ 0)
    (hm : IsLocalMaxOn (pointLikelihood R x y) feasible (rho, b, c)) :
    rho = calibratedRatio (x.length + y.length) := by
  have hb1 : b < 1 := h.2.2.2.1.trans h.2.1
  have hbne : b ≠ 1 := ne_of_lt hb1
  have hval := scalePoint_one rho b c hbne
  have hH : kernel b (diagonal rho b) c R x y ≠ 0 := by
    intro hz
    apply hL
    simp [likelihood, hz]
  have ht : Tendsto (scalePoint rho b c) (𝓝 (1 : ℝ))
      (𝓝[feasible] (rho, b, c)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [ContinuousAt, hval] using (scalePoint_continuous (rho := rho) (b := b) (c := c) hb1)
    · exact scalePoint_eventually_feasible h
  have hmc : IsLocalMax (fun s => pointLikelihood R x y (scalePoint rho b c s)) 1 := by
    change IsMaxFilter _ (𝓝 (1 : ℝ)) 1
    have hm' : IsMaxFilter (pointLikelihood R x y) (𝓝[feasible] (scalePoint rho b c 1))
        (scalePoint rho b c 1) := by simpa only [IsLocalMaxOn, hval] using hm
    exact hm'.comp_of_tendsto (by simpa only [hval] using ht)
  have hden : ∀ᶠ s in 𝓝 (1 : ℝ), 1 - s * b ≠ 0 := by
    have ht' : ContinuousAt (fun s : ℝ => 1 - s * b) 1 := by fun_prop
    exact ht'.eventually_ne (by simpa using (show 1 - b ≠ 0 by linarith))
  have heq : (fun s => pointLikelihood R x y (scalePoint rho b c s)) =ᶠ[𝓝 (1 : ℝ)]
      scalePolynomial (x.length + y.length) rho b
        (kernel b (diagonal rho b) c R x y) := by
    filter_upwards [hden] with s hs
    exact likelihood_scale R x y rho b c s hs
  apply scale_local_max_ratio (x.length + y.length) rho b _ hbne hH
  exact heq.isLocalMax_iff.mp hmc

end IndelProfile
