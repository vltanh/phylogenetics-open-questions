module

public import LogDetAnomalies.Prevalence

@[expose] public section

noncomputable section

namespace LogDetAnomalies

/-- The exact phase boundary for population logDet on the specified biological pair law. -/
theorem network_zone_exists_iff (c : Clock) (r : Rates) {s alpha : ℝ}
    (hs : 0 < s) (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1) :
    let p := coefficients c r s
    (∃ q : ℝ, 0 < q ∧ q < 1 ∧
      populationLogDet (crossTransform p q) < populationLogDet (sisterTransform p q alpha)) ↔
      alpha < criticalCorrelation (endpoint0 p) (endpoint1 p) (curvature p) := by
  let p := coefficients c r s
  obtain ⟨_,_,_,_,_,_,_,_,_,he0,he1,hk⟩ := physical_coefficients c r hs
  have hx : (∃ q : ℝ, 0 < q ∧ q < 1 ∧
      populationLogDet (crossTransform p q) < populationLogDet (sisterTransform p q alpha)) ↔
      (∃ q : ℝ, 0 < q ∧ q < 1 ∧
        contrast (endpoint0 p) (endpoint1 p) ((1 - alpha) * curvature p) q < 0) := by
    constructor
    · rintro ⟨q,hq0,hq1,han⟩
      exact ⟨q,hq0,hq1,(network_anomaly_iff c r hs hq0.le hq1.le ha0 ha1).mp han⟩
    · rintro ⟨q,hq0,hq1,han⟩
      exact ⟨q,hq0,hq1,(network_anomaly_iff c r hs hq0.le hq1.le ha0 ha1).mpr han⟩
  exact hx.trans ((zone_exists_iff he0 he1).trans (correlation_threshold_iff hk))

theorem network_interval (c : Clock) (r : Rates) {s alpha q : ℝ}
    (hs : 0 < s) (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hzone : alpha < criticalCorrelation (endpoint0 (coefficients c r s))
      (endpoint1 (coefficients c r s)) (curvature (coefficients c r s))) :
    let p := coefficients c r s
    let h := (1 - alpha) * curvature p
    populationLogDet (crossTransform p q) < populationLogDet (sisterTransform p q alpha) ↔
      lowerRoot (endpoint0 p) (endpoint1 p) h < q ∧
        q < upperRoot (endpoint0 p) (endpoint1 p) h := by
  obtain ⟨_,_,_,_,_,_,_,_,_,he0,he1,hk⟩ := physical_coefficients c r hs
  have hh := (correlation_threshold_iff hk).mpr hzone
  exact (network_anomaly_iff c r hs hq0 hq1 ha0 ha1).trans (full_interval he0 he1 hh q)

theorem network_common_inheritance (c : Clock) (r : Rates) {s q : ℝ}
    (hs : 0 < s) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ¬populationLogDet (crossTransform (coefficients c r s) q) <
      populationLogDet (sisterTransform (coefficients c r s) q 1) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,he0,he1,_⟩ := physical_coefficients c r hs
  have hp := common_inheritance_positive he0 he1 hq0 hq1
  intro han
  have hn := (network_anomaly_iff c r hs hq0 hq1 (by norm_num) (by norm_num)).mp han
  norm_num at hn
  linarith

end LogDetAnomalies
