module

public import LogDetAnomalies.Network

@[expose] public section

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
  have width : eps ∈ Set.Ioo (0:ℝ) (1/2) := ⟨heps0,heps1⟩
  have corr : alpha ∈ Set.Ico (0:ℝ) 1 := ⟨ha0,ha1⟩
  have hqnonneg : 0 ≤ q := width.1.le.trans hq0
  have hqle : q ≤ 1 := hq1.trans (sub_le_self _ width.1.le)
  have hprod0 : 0 ≤ q * (1 - q) := mul_nonneg hqnonneg (sub_nonneg.mpr hqle)
  have hepsprod : eps * (1 - eps) ≤ q * (1 - q) := by
    have ht := mul_nonneg (sub_nonneg.mpr hq0) (sub_nonneg.mpr hq1)
    nlinarith
  have hkhalf : gap / 2 ≤ k := by
    have hm := mul_le_mul_of_nonneg_right hhalf hg.le
    nlinarith
  have hw0 := mul_le_mul_of_nonneg_left he0 (sub_nonneg.mpr hqle)
  have hw1 := mul_le_mul_of_nonneg_left he1 hqnonneg
  have hm1 := mul_le_mul_of_nonneg_left hkhalf (sub_nonneg.mpr corr.2.le)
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

private def sharedGap (c : Clock) (s shared ancestral : ℝ) : ℝ :=
  let O := rootTransform s ancestral c.root
  stage s shared c.donor c.root O - O

private theorem eq_sharedGap (c : Clock) (r : Rates) (s : ℝ) :
    (coefficients c r s).C - (coefficients c r s).O = sharedGap c s r.shared r.ancestral :=
  rfl

private theorem sharedGap_bounds (c : Clock) {s shared ancestral : ℝ}
    (hs : 0 < s) (hshared : 0 < shared) (hancestral : 0 < ancestral) :
    0 < sharedGap c s shared ancestral ∧ sharedGap c s shared ancestral ≤ 1 := by
  obtain ⟨hO0, hOb⟩ := root_bounds hs hancestral (age := c.root)
  have hU : 0 < c.donor := (c.tau_pos.trans c.tau_hybrid).trans c.hybrid_donor
  obtain ⟨hOC,hCb,_⟩ := stage_bounds hs hshared hU.le c.donor_root hO0.le hOb.le
  have hexp : Real.exp (-s * c.donor) ≤ 1 := by
    simpa using Real.exp_le_exp.mpr (show -s * c.donor ≤ 0 by nlinarith only [mul_pos hs hU])
  dsimp only [sharedGap]
  exact ⟨sub_pos.mpr hOC, (sub_le_self _ hO0.le).trans (hCb.trans hexp)⟩

private theorem weightedGap_bounds {g alpha eps : ℝ} (hg0 : 0 < g) (hg1 : g ≤ 1)
    (ha0 : 0 ≤ alpha) (ha1 : alpha < 1) (heps0 : 0 < eps) (heps1 : eps < 1 / 2) :
    0 < (1 - alpha) * g * eps * (1 - eps) ∧ (1 - alpha) * g * eps * (1 - eps) ≤ 1 := by
  have hepslt : eps < 1 := by linarith only [heps1]
  have htop := mul_pos (sub_pos.mpr ha1) hg0
  refine ⟨mul_pos (mul_pos htop heps0) (sub_pos.mpr hepslt), ?_⟩
  calc
    (1 - alpha) * g * eps * (1 - eps) ≤ (1 - alpha) * g * eps := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (sub_le_self 1 heps0.le) (mul_pos htop heps0).le
    _ ≤ (1 - alpha) * g := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hepslt.le htop.le
    _ ≤ g := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (sub_le_self 1 ha0) hg0.le
    _ ≤ 1 := hg1

private theorem low_rate_budget (c : Clock) {low shared ancestral : ℝ}
    (hl : 0 < low) (hs : 0 < shared) (ha : 0 < ancestral) :
    branchBudget c (lowRates low shared ancestral hl hs ha) = low * totalLowDuration c := by
  dsimp [branchBudget, lowRates, totalLowDuration]
  ring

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
  let gap := sharedGap c s shared ancestral
  let G : ℝ := (1 - alpha) * gap * eps * (1 - eps)
  obtain ⟨hg0,hg1⟩ := sharedGap_bounds c hs hshared hancestral
  obtain ⟨hG0,hG1⟩ : 0 < G ∧ G ≤ 1 := weightedGap_bounds hg0 hg1 ha0 ha1 heps0 heps1
  have hL : 0 < totalLowDuration c :=
    add_pos (add_pos (sub_pos.mpr c.tau_hybrid)
      (sub_pos.mpr (c.hybrid_donor.trans c.donor_root))) (sub_pos.mpr c.hybrid_donor)
  let low : ℝ := G / (4 * totalLowDuration c)
  have hlow : 0 < low := div_pos hG0 (mul_pos (by norm_num) hL)
  let r := lowRates low shared ancestral hlow hshared hancestral
  have hg : (coefficients c r s).C - (coefficients c r s).O = gap := eq_sharedGap c r s
  have hbudget : branchBudget c r = G / 4 := by
    calc
      branchBudget c r = low * totalLowDuration c := low_rate_budget c hlow hshared hancestral
      _ = G / 4 := by
        dsimp only [low]
        field_simp [ne_of_gt hL]
  have hhalf : branchBudget c r ≤ 1 / 2 := by
    rw [hbudget]
    linarith only [hG1]
  have hsmall : branchBudget c r ≤
      (1 - alpha) * ((coefficients c r s).C - (coefficients c r s).O) * eps * (1 - eps) / 4 := by
    rw [hbudget, hg]
  exact ⟨r, rfl, rfl, rfl, rfl,
    network_uniform_interval c r hs heps0 heps1 ha0 ha1 hhalf hsmall⟩

end LogDetAnomalies
