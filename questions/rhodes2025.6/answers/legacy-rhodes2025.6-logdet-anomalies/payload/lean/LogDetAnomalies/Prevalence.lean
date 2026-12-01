import LogDetAnomalies.Network

noncomputable section

namespace LogDetAnomalies

theorem uniform_contrast_bound {e0 e1 k gap eps alpha budget q : ℝ}
    (hg : 0 < gap) (heps0 : 0 < eps) (heps1 : eps < 1 / 2)
    (ha0 : 0 ≤ alpha) (ha1 : alpha < 1) (hq0 : eps ≤ q) (hq1 : q ≤ 1 - eps)
    (he0 : e0 ≤ budget) (he1 : e1 ≤ budget)
    (hk : (1 - budget) * gap ≤ k) (hhalf : budget ≤ 1 / 2)
    (hbudget : budget ≤ (1 - alpha) * gap * eps * (1 - eps) / 4) :
    contrast e0 e1 ((1 - alpha) * k) q ≤
      -((1 - alpha) * gap * eps * (1 - eps)) / 4 := by
  have hqnonneg : 0 ≤ q := heps0.le.trans hq0
  have hqle : q ≤ 1 := by linarith
  have hprod0 : 0 ≤ q * (1 - q) := mul_nonneg hqnonneg (sub_nonneg.mpr hqle)
  have hepsprod : eps * (1 - eps) ≤ q * (1 - q) := by
    have ht := mul_nonneg (sub_nonneg.mpr hq0) (sub_nonneg.mpr hq1)
    nlinarith
  have hkhalf : gap / 2 ≤ k := by
    have hm := mul_le_mul_of_nonneg_right hhalf hg.le
    nlinarith
  have hw0 := mul_le_mul_of_nonneg_left he0 (sub_nonneg.mpr hqle)
  have hw1 := mul_le_mul_of_nonneg_left he1 hqnonneg
  have hm1 := mul_le_mul_of_nonneg_left hkhalf (sub_nonneg.mpr ha1.le)
  have hm2 := mul_le_mul_of_nonneg_right hm1 hprod0
  have hm3 := mul_le_mul_of_nonneg_left hepsprod
    (mul_nonneg (sub_nonneg.mpr ha1.le) (div_nonneg hg.le (by norm_num : (0:ℝ) ≤ 2)))
  dsimp [contrast]
  nlinarith

/-- A finite quantitative condition makes the whole prescribed inheritance interval anomalous. -/
theorem network_uniform_interval (c : Clock) (r : Rates) {s eps alpha : ℝ}
    (hs : 0 < s) (heps0 : 0 < eps) (heps1 : eps < 1 / 2)
    (ha0 : 0 ≤ alpha) (ha1 : alpha < 1)
    (hhalf : branchBudget c r ≤ 1 / 2)
    (hbudget : branchBudget c r ≤ (1 - alpha) *
      ((coefficients c r s).C - (coefficients c r s).O) * eps * (1 - eps) / 4) :
    ∀ q : ℝ, eps ≤ q → q ≤ 1 - eps →
      populationLogDet (crossTransform (coefficients c r s) q) <
        populationLogDet (sisterTransform (coefficients c r s) q alpha) := by
  let p := coefficients c r s
  obtain ⟨hO0,hOC,hCD,hON,hCb,hDb,hNb,hv0,hv1,hE0,hE1,hK⟩ :=
    physical_coefficients c r hs
  obtain ⟨he0,he1,hk⟩ := physical_gain_bounds c r hs
  have hstem : 0 ≤ r.stem * (c.hybrid - c.tau) := by
    exact mul_nonneg r.stem_pos.le (sub_nonneg.mpr c.tau_hybrid.le)
  have hnative : 0 ≤ r.native * (c.root - c.hybrid) := by
    exact mul_nonneg r.native_pos.le
      (sub_nonneg.mpr (c.hybrid_donor.trans c.donor_root).le)
  have hdonor : 0 ≤ r.donor * (c.donor - c.hybrid) := by
    exact mul_nonneg r.donor_pos.le (sub_nonneg.mpr c.hybrid_donor.le)
  have he0b : endpoint0 p ≤ branchBudget c r := by
    dsimp [branchBudget]
    linarith
  have he1b : endpoint1 p ≤ branchBudget c r := by
    dsimp [branchBudget]
    linarith
  have hkb : (1 - branchBudget c r) * (p.C - p.O) ≤ curvature p := by
    have hm := mul_le_mul_of_nonneg_right
      (show 1 - branchBudget c r ≤ 1 - r.stem * (c.hybrid - c.tau) by
        dsimp [branchBudget]
        linarith) (show 0 ≤ p.C - p.O by linarith)
    exact hm.trans hk
  intro q hq0 hq1
  have hbound := uniform_contrast_bound
    (show 0 < p.C - p.O by linarith) heps0 heps1 ha0 ha1 hq0 hq1
    he0b he1b hkb hhalf hbudget
  have hG : 0 < (1 - alpha) * (p.C - p.O) * eps * (1 - eps) := by
    apply mul_pos
    · exact mul_pos (mul_pos (sub_pos.mpr ha1) (sub_pos.mpr hOC)) heps0
    · linarith
  apply (network_anomaly_iff c r hs (by linarith) (by linarith) ha0 ha1.le).mpr
  linarith

/-- The bound is constructive at every fixed positive clock and fixed shared/root rates.
Only the three rates on the stem and two parental edges are chosen small. -/
theorem arbitrary_conditional_coverage (c : Clock) {s shared ancestral eps alpha : ℝ}
    (hs : 0 < s) (hshared : 0 < shared) (hancestral : 0 < ancestral)
    (heps0 : 0 < eps) (heps1 : eps < 1 / 2) (ha0 : 0 ≤ alpha) (ha1 : alpha < 1) :
    ∃ r : Rates, r.shared = shared ∧ r.ancestral = ancestral ∧
      r.stem = r.donor ∧ r.stem = r.native ∧
      (∀ q : ℝ, eps ≤ q → q ≤ 1 - eps →
        populationLogDet (crossTransform (coefficients c r s) q) <
          populationLogDet (sisterTransform (coefficients c r s) q alpha)) := by
  let r0 := lowRates 1 shared ancestral (by norm_num) hshared hancestral
  let p0 := coefficients c r0 s
  let gap : ℝ := p0.C - p0.O
  obtain ⟨hO0,hOC,hCD,hON,hCb,hDb,hNb,hv0,hv1,hE0,hE1,hK⟩ :=
    physical_coefficients c r0 hs
  have hg0 : 0 < gap := sub_pos.mpr hOC
  have hU : 0 < c.donor := (c.tau_pos.trans c.tau_hybrid).trans c.hybrid_donor
  have hexp : Real.exp (-s * c.donor) < 1 := by
    simpa using Real.exp_lt_exp.mpr (show -s * c.donor < 0 by nlinarith)
  have hg1 : gap ≤ 1 := by dsimp [gap,p0]; linarith
  let G : ℝ := (1 - alpha) * gap * eps * (1 - eps)
  have hG0 : 0 < G := by
    dsimp [G]
    apply mul_pos
    · exact mul_pos (mul_pos (sub_pos.mpr ha1) hg0) heps0
    · linarith
  have hG1 : G ≤ 1 := by
    have hepsle : eps ≤ 1 := by linarith
    have ha : (1 - alpha) * gap ≤ gap := by
      have hm := mul_le_mul_of_nonneg_right (show 1 - alpha ≤ 1 by linarith) hg0.le
      simpa using hm
    have hb := mul_le_mul_of_nonneg_left hepsle
      (mul_nonneg (sub_nonneg.mpr ha1.le) hg0.le)
    have hc := mul_le_mul_of_nonneg_left (show 1 - eps ≤ 1 by linarith)
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr ha1.le) hg0.le) heps0.le)
    dsimp [G]
    nlinarith
  have hL : 0 < totalLowDuration c := by
    dsimp [totalLowDuration]
    linarith [c.tau_hybrid, c.hybrid_donor, c.donor_root]
  let low : ℝ := G / (4 * totalLowDuration c)
  have hlow : 0 < low := div_pos hG0 (mul_pos (by norm_num) hL)
  let r := lowRates low shared ancestral hlow hshared hancestral
  have hg : (coefficients c r s).C - (coefficients c r s).O = gap := rfl
  have hbudget : branchBudget c r = G / 4 := by
    dsimp [branchBudget,r,lowRates,low,totalLowDuration]
    field_simp [ne_of_gt hL]
    <;> ring
  refine ⟨r,rfl,rfl,rfl,rfl,?_⟩
  apply network_uniform_interval c r hs heps0 heps1 ha0 ha1
  · rw [hbudget]
    linarith
  · rw [hbudget,hg]
    exact le_rfl

end LogDetAnomalies
