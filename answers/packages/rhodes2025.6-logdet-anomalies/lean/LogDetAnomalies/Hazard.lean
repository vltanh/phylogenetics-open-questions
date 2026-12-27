import LogDetAnomalies.Defs

noncomputable section
open MeasureTheory Set

namespace LogDetAnomalies

theorem survival_bounds {k a b : ℝ} (hk : 0 < k) (hab : a < b) :
    0 < survival k a b ∧ survival k a b < 1 ∧
      1 - survival k a b ≤ k * (b - a) := by
  have hn : -k * (b - a) < 0 := by nlinarith
  have hx := Real.add_one_le_exp (-k * (b - a))
  refine ⟨Real.exp_pos _, ?_, ?_⟩
  · simpa [survival] using (Real.exp_lt_exp.mpr hn)
  · dsimp [survival]
    linarith

theorem hazard_mass (k a b : ℝ) :
    (∫ t in a..b, hazardDensity k a t) = 1 - survival k a b := by
  have hd (x : ℝ) :
      HasDerivAt (fun t : ℝ => -Real.exp (-k * (t - a)))
        (hazardDensity k a x) x := by
    convert ((((hasDerivAt_id x).sub_const a).const_mul (-k)).exp).neg using 1
    · funext t
      apply congrArg (fun u : ℝ => -Real.exp u)
      rfl
    · simp [hazardDensity, mul_comm]
  have hi : IntervalIntegrable (hazardDensity k a) volume a b := by
    apply Continuous.intervalIntegrable
    unfold hazardDensity
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi]
  simp [survival, sub_eq_add_neg, add_comm]

theorem early_closed {s k a b : ℝ} (hks : k + s ≠ 0) :
    early s k a b = Real.exp (-s * a) * (k / (k + s)) *
      (1 - Real.exp (-(k + s) * (b - a))) := by
  let F : ℝ → ℝ := fun t => -(k / (k + s)) * Real.exp (-s * t - k * (t - a))
  have hd (x : ℝ) :
      HasDerivAt F (Real.exp (-s * x) * hazardDensity k a x) x := by
    have hg : HasDerivAt (fun t : ℝ => -s * t - k * (t - a)) (-s - k) x := by
      convert (((hasDerivAt_id x).const_mul (-s)).sub
        (((hasDerivAt_id x).sub_const a).const_mul k)) using 1
      · funext t
        simp only [Pi.sub_apply, id_eq]
      · ring
    have hraw := hg.exp.const_mul (-(k / (k + s)))
    have he : Real.exp (-s * x - k * (x - a)) =
        Real.exp (-s * x) * Real.exp (-k * (x - a)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hc : -(k / (k + s)) * (Real.exp (-s * x - k * (x - a)) * (-s - k)) =
        Real.exp (-s * x) * hazardDensity k a x := by
      rw [he]
      dsimp [hazardDensity]
      field_simp [hks]
      <;> ring
    simpa only [hc] using hraw
  have hi : IntervalIntegrable
      (fun t => Real.exp (-s * t) * hazardDensity k a t) volume a b := by
    apply Continuous.intervalIntegrable
    unfold hazardDensity
    fun_prop
  have he : Real.exp (-s * b - k * (b - a)) =
      Real.exp (-s * a) * Real.exp (-(k + s) * (b - a)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold early
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi]
  dsimp [F]
  simp only [sub_self, mul_zero, sub_zero]
  rw [he]
  ring

theorem early_bounds {s k a b : ℝ} (hs : 0 < s) (hk : 0 < k) (hab : a < b) :
    (1 - survival k a b) * Real.exp (-s * b) < early s k a b ∧
      early s k a b ≤ (1 - survival k a b) * Real.exp (-s * a) := by
  have hc : Continuous (hazardDensity k a) := by unfold hazardDensity; fun_prop
  have hlo : (∫ t in a..b, Real.exp (-s * b) * hazardDensity k a t) <
      early s k a b := by
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
    · exact (continuous_const.mul hc).continuousOn
    · unfold hazardDensity
      fun_prop
    · intro t ht
      apply mul_le_mul_of_nonneg_right
      · exact Real.exp_le_exp.mpr (by nlinarith [ht.2])
      · exact mul_nonneg hk.le (Real.exp_pos _).le
    · refine ⟨a, ⟨le_rfl, hab.le⟩, ?_⟩
      apply mul_lt_mul_of_pos_right
      · exact Real.exp_lt_exp.mpr (by nlinarith)
      · exact mul_pos hk (Real.exp_pos _)
  have hhi : early s k a b ≤
      (∫ t in a..b, Real.exp (-s * a) * hazardDensity k a t) := by
    apply intervalIntegral.integral_mono_on hab.le
    · apply Continuous.intervalIntegrable
      unfold hazardDensity
      fun_prop
    · exact (continuous_const.mul hc).intervalIntegrable _ _
    · intro t ht
      apply mul_le_mul_of_nonneg_right
      · exact Real.exp_le_exp.mpr (by nlinarith [ht.1])
      · exact mul_nonneg hk.le (Real.exp_pos _).le
  rw [intervalIntegral.integral_const_mul, hazard_mass] at hlo hhi
  constructor <;> nlinarith

/-- A finite-rate edge strictly improves its suffix transform; its improvement is at most
its coalescence rate times its duration. No inequality about network distances is assumed. -/
theorem stage_bounds {s k a b tail : ℝ} (hs : 0 < s) (hk : 0 < k)
    (ha : 0 ≤ a) (hab : a < b) (ht0 : 0 ≤ tail)
    (ht : tail ≤ Real.exp (-s * b)) :
    tail < stage s k a b tail ∧
      stage s k a b tail ≤ Real.exp (-s * a) ∧
      stage s k a b tail - tail ≤ k * (b - a) := by
  obtain ⟨hv0, hv1, hvk⟩ := survival_bounds hk hab
  obtain ⟨hlo, hhi⟩ := early_bounds hs hk hab
  have hea : Real.exp (-s * a) ≤ 1 := by
    simpa using Real.exp_le_exp.mpr (show -s * a ≤ 0 by nlinarith)
  have heba : Real.exp (-s * b) ≤ Real.exp (-s * a) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hlow := mul_le_mul_of_nonneg_left ht (show 0 ≤ 1 - survival k a b by linarith)
  have htail := mul_le_mul_of_nonneg_left (ht.trans heba) hv0.le
  have hmass := mul_le_mul_of_nonneg_left hea (show 0 ≤ 1 - survival k a b by linarith)
  have hsub := mul_nonneg (show 0 ≤ 1 - survival k a b by linarith) ht0
  dsimp [stage]
  constructor
  · nlinarith
  constructor
  · nlinarith
  · nlinarith

theorem root_bounds {s k age : ℝ} (hs : 0 < s) (hk : 0 < k) :
    0 < rootTransform s k age ∧ rootTransform s k age < Real.exp (-s * age) := by
  have hsum : 0 < k + s := add_pos hk hs
  have hratio0 : 0 < k / (k + s) := div_pos hk hsum
  have hratio1 : k / (k + s) < 1 := (div_lt_one hsum).mpr (by linarith)
  unfold rootTransform
  constructor
  · positivity
  · simpa using mul_lt_mul_of_pos_left hratio1 (Real.exp_pos (-s * age))

theorem physical_coefficients (c : Clock) (r : Rates) {s : ℝ} (hs : 0 < s) :
    let p := coefficients c r s
    0 < p.O ∧ p.O < p.C ∧ p.C < p.D ∧ p.O < p.N ∧
      p.C ≤ Real.exp (-s * c.donor) ∧
      p.D ≤ Real.exp (-s * c.hybrid) ∧
      p.N ≤ Real.exp (-s * c.hybrid) ∧
      0 < p.v ∧ p.v < 1 ∧
      0 < endpoint0 p ∧ 0 < endpoint1 p ∧ 0 < curvature p := by
  have hH : 0 < c.hybrid := c.tau_pos.trans c.tau_hybrid
  have hU : 0 < c.donor := hH.trans c.hybrid_donor
  have hHR : c.hybrid < c.root := c.hybrid_donor.trans c.donor_root
  obtain ⟨hO0, hOb⟩ := root_bounds hs r.ancestral_pos (age := c.root)
  obtain ⟨hOC, hCb, _⟩ := stage_bounds hs r.shared_pos hU.le c.donor_root hO0.le hOb.le
  obtain ⟨hCD, hDb, _⟩ := stage_bounds hs r.donor_pos hH.le c.hybrid_donor
    (hO0.trans hOC).le hCb
  obtain ⟨hON, hNb, _⟩ := stage_bounds hs r.native_pos hH.le hHR hO0.le hOb.le
  obtain ⟨hv0, hv1, _⟩ := survival_bounds r.stem_pos c.tau_hybrid
  obtain ⟨hNB, _, _⟩ := stage_bounds hs r.stem_pos c.tau_pos.le c.tau_hybrid
    (hO0.trans hON).le hNb
  obtain ⟨hDB, _, _⟩ := stage_bounds hs r.stem_pos c.tau_pos.le c.tau_hybrid
    ((hO0.trans hOC).trans hCD).le hDb
  dsimp [coefficients, endpoint0, endpoint1, curvature]
  refine ⟨hO0, hOC, hCD, hON, hCb, hDb, hNb, hv0, hv1, ?_, ?_, ?_⟩
  · exact sub_pos.mpr (hON.trans hNB)
  · exact sub_pos.mpr (hCD.trans hDB)
  · apply mul_pos hv0
    linarith

theorem physical_gain_bounds (c : Clock) (r : Rates) {s : ℝ} (hs : 0 < s) :
    let p := coefficients c r s
    endpoint0 p ≤ r.stem * (c.hybrid - c.tau) + r.native * (c.root - c.hybrid) ∧
    endpoint1 p ≤ r.stem * (c.hybrid - c.tau) + r.donor * (c.donor - c.hybrid) ∧
    (1 - r.stem * (c.hybrid - c.tau)) * (p.C - p.O) ≤ curvature p := by
  obtain ⟨hO0,hOC,hCD,hON,hCb,hDb,hNb,hv0,hv1,hE0,hE1,hK⟩ :=
    physical_coefficients c r hs
  have hH : 0 < c.hybrid := c.tau_pos.trans c.tau_hybrid
  have hHR : c.hybrid < c.root := c.hybrid_donor.trans c.donor_root
  obtain ⟨_,hOb⟩ := root_bounds hs r.ancestral_pos (age := c.root)
  obtain ⟨_,_,hNgain⟩ := stage_bounds hs r.native_pos hH.le hHR hO0.le hOb.le
  obtain ⟨_,_,hDgain⟩ := stage_bounds hs r.donor_pos hH.le c.hybrid_donor
    (hO0.trans hOC).le hCb
  obtain ⟨_,_,hBgainN⟩ := stage_bounds hs r.stem_pos c.tau_pos.le c.tau_hybrid
    (hO0.trans hON).le hNb
  obtain ⟨_,_,hBgainD⟩ := stage_bounds hs r.stem_pos c.tau_pos.le c.tau_hybrid
    ((hO0.trans hOC).trans hCD).le hDb
  obtain ⟨_,_,hvs⟩ := survival_bounds r.stem_pos c.tau_hybrid
  constructor
  · dsimp [coefficients, endpoint0, stage] at *
    linarith
  constructor
  · dsimp [coefficients, endpoint1, stage] at *
    linarith
  · have hgap : 0 ≤ (coefficients c r s).C - (coefficients c r s).O := by linarith
    have hx : (coefficients c r s).C - (coefficients c r s).O ≤
        (coefficients c r s).D + (coefficients c r s).N - 2 * (coefficients c r s).O := by
      linarith
    have hm := mul_le_mul_of_nonneg_left hx hv0.le
    have hm2 := mul_le_mul_of_nonneg_right
      (show 1 - r.stem * (c.hybrid - c.tau) ≤ (coefficients c r s).v by
        simpa [coefficients] using (show 1 - r.stem * (c.hybrid - c.tau) ≤
          survival r.stem c.tau c.hybrid by linarith)) hgap
    exact hm2.trans hm

end LogDetAnomalies
