import LogDetAnomalies.Main

noncomputable section

namespace LogDetAnomaliesChallenge

open LogDetAnomalies

theorem survival_bounds {k a b : ℝ} (hk : 0 < k) (hab : a < b) :
    0 < survival k a b ∧ survival k a b < 1 ∧
      1 - survival k a b ≤ k * (b - a) := by
  exact LogDetAnomalies.survival_bounds hk hab

theorem hazard_mass (k a b : ℝ) :
    (∫ t in a..b, hazardDensity k a t) = 1 - survival k a b := by
  exact LogDetAnomalies.hazard_mass k a b

theorem early_closed {s k a b : ℝ} (hks : k + s ≠ 0) :
    early s k a b = Real.exp (-s * a) * (k / (k + s)) *
      (1 - Real.exp (-(k + s) * (b - a))) := by
  exact LogDetAnomalies.early_closed hks

theorem early_bounds {s k a b : ℝ} (hs : 0 < s) (hk : 0 < k) (hab : a < b) :
    (1 - survival k a b) * Real.exp (-s * b) < early s k a b ∧
      early s k a b ≤ (1 - survival k a b) * Real.exp (-s * a) := by
  exact LogDetAnomalies.early_bounds hs hk hab

theorem stage_bounds {s k a b tail : ℝ} (hs : 0 < s) (hk : 0 < k)
    (ha : 0 ≤ a) (hab : a < b) (ht0 : 0 ≤ tail)
    (ht : tail ≤ Real.exp (-s * b)) :
    tail < stage s k a b tail ∧
      stage s k a b tail ≤ Real.exp (-s * a) ∧
      stage s k a b tail - tail ≤ k * (b - a) := by
  exact LogDetAnomalies.stage_bounds hs hk ha hab ht0 ht

theorem root_bounds {s k age : ℝ} (hs : 0 < s) (hk : 0 < k) :
    0 < rootTransform s k age ∧ rootTransform s k age < Real.exp (-s * age) := by
  exact LogDetAnomalies.root_bounds hs hk

theorem physical_coefficients (c : Clock) (r : Rates) {s : ℝ} (hs : 0 < s) :
    let p := coefficients c r s
    0 < p.O ∧ p.O < p.C ∧ p.C < p.D ∧ p.O < p.N ∧
      p.C ≤ Real.exp (-s * c.donor) ∧
      p.D ≤ Real.exp (-s * c.hybrid) ∧
      p.N ≤ Real.exp (-s * c.hybrid) ∧
      0 < p.v ∧ p.v < 1 ∧
      0 < endpoint0 p ∧ 0 < endpoint1 p ∧ 0 < curvature p := by
  exact LogDetAnomalies.physical_coefficients c r hs

theorem physical_gain_bounds (c : Clock) (r : Rates) {s : ℝ} (hs : 0 < s) :
    let p := coefficients c r s
    endpoint0 p ≤ r.stem * (c.hybrid - c.tau) + r.native * (c.root - c.hybrid) ∧
    endpoint1 p ≤ r.stem * (c.hybrid - c.tau) + r.donor * (c.donor - c.hybrid) ∧
    (1 - r.stem * (c.hybrid - c.tau)) * (p.C - p.O) ≤ curvature p := by
  exact LogDetAnomalies.physical_gain_bounds c r hs

theorem routing_identity (p : Coefficients) (q alpha : ℝ) :
    sisterTransform p q alpha - crossTransform p q =
      contrast (endpoint0 p) (endpoint1 p) ((1 - alpha) * curvature p) q := by
  exact LogDetAnomalies.routing_identity p q alpha

theorem square_decomposition {e0 e1 : ℝ} (he0 : 0 ≤ e0) (he1 : 0 ≤ e1)
    (h q : ℝ) :
    contrast e0 e1 h q = ((1 - q) * Real.sqrt e0 - q * Real.sqrt e1) ^ 2 +
      q * (1 - q) * (threshold e0 e1 - h) := by
  exact LogDetAnomalies.square_decomposition he0 he1 h q

theorem no_zone_below_threshold {e0 e1 h q : ℝ}
    (he0 : 0 ≤ e0) (he1 : 0 ≤ e1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hh : h ≤ threshold e0 e1) : 0 ≤ contrast e0 e1 h q := by
  exact LogDetAnomalies.no_zone_below_threshold he0 he1 hq0 hq1 hh

theorem zone_exists_iff {e0 e1 h : ℝ} (he0 : 0 < e0) (he1 : 0 < e1) :
    (∃ q : ℝ, 0 < q ∧ q < 1 ∧ contrast e0 e1 h q < 0) ↔ threshold e0 e1 < h := by
  exact LogDetAnomalies.zone_exists_iff he0 he1

theorem common_inheritance_positive {e0 e1 q : ℝ} (he0 : 0 < e0) (he1 : 0 < e1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : 0 < contrast e0 e1 0 q := by
  exact LogDetAnomalies.common_inheritance_positive he0 he1 hq0 hq1

theorem correlation_threshold_iff {e0 e1 k alpha : ℝ} (hk : 0 < k) :
    threshold e0 e1 < (1 - alpha) * k ↔ alpha < criticalCorrelation e0 e1 k := by
  exact LogDetAnomalies.correlation_threshold_iff hk

theorem discriminant_positive {e0 e1 h : ℝ} (he0 : 0 < e0) (he1 : 0 < e1)
    (hh : threshold e0 e1 < h) : 0 < discriminant e0 e1 h := by
  exact LogDetAnomalies.discriminant_positive he0 he1 hh

theorem root_factorization {e0 e1 h q : ℝ} (hh : h ≠ 0)
    (hd : 0 ≤ discriminant e0 e1 h) :
    contrast e0 e1 h q = h * (q - lowerRoot e0 e1 h) * (q - upperRoot e0 e1 h) := by
  exact LogDetAnomalies.root_factorization hh hd

theorem roots_inside {e0 e1 h : ℝ} (he0 : 0 < e0) (he1 : 0 < e1)
    (hh : threshold e0 e1 < h) :
    0 < lowerRoot e0 e1 h ∧ lowerRoot e0 e1 h < upperRoot e0 e1 h ∧
      upperRoot e0 e1 h < 1 := by
  exact LogDetAnomalies.roots_inside he0 he1 hh

theorem full_interval {e0 e1 h : ℝ} (he0 : 0 < e0) (he1 : 0 < e1)
    (hh : threshold e0 e1 < h) (q : ℝ) :
    contrast e0 e1 h q < 0 ↔ lowerRoot e0 e1 h < q ∧ q < upperRoot e0 e1 h := by
  exact LogDetAnomalies.full_interval he0 he1 hh q

theorem interval_width {e0 e1 h : ℝ} (hh : h ≠ 0) :
    upperRoot e0 e1 h - lowerRoot e0 e1 h = Real.sqrt (discriminant e0 e1 h) / h := by
  exact LogDetAnomalies.interval_width hh

theorem correlation_monotone {e0 e1 k q a b : ℝ}
    (hk : 0 ≤ k) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hab : a ≤ b) :
    contrast e0 e1 ((1 - a) * k) q ≤ contrast e0 e1 ((1 - b) * k) q := by
  exact LogDetAnomalies.correlation_monotone hk hq0 hq1 hab

theorem literal_network_display :
    (∀ route : Bool, ∃ v : Fin 7,
      ancestor route v 0 ∧ ancestor route v 1 ∧ ¬ancestor route v 2) ∧
    ¬displaysPair 0 2 1 ∧ ¬displaysPair 1 2 0 := by
  exact LogDetAnomalies.literal_network_display

theorem literal_network_edges :
    (∀ e ∈ networkEdges, e.2.val < e.1.val) ∧
    (∀ v : Fin 7,
      ((networkEdges.filter (fun e => e.2 = v)).card,
        (networkEdges.filter (fun e => e.1 = v)).card) =
      if v = 6 then (0,2) else if v = 4 then (2,1)
      else if v = 3 ∨ v = 5 then (1,2) else (1,0)) ∧
    (∀ v : Fin 7, ancestor true 6 v ∧ ancestor false 6 v) := by
  exact LogDetAnomalies.literal_network_edges

theorem routing_weights {q alpha : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1) :
    0 ≤ discordantRouting q alpha ∧ 0 ≤ q - discordantRouting q alpha ∧
      0 ≤ 1 - q - discordantRouting q alpha ∧
      (q - discordantRouting q alpha) + (1 - q - discordantRouting q alpha) +
        2 * discordantRouting q alpha = 1 := by
  exact LogDetAnomalies.routing_weights hq0 hq1 ha0 ha1

theorem physical_transforms_positive (c : Clock) (r : Rates) {s q alpha : ℝ}
    (hs : 0 < s) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1) :
    0 < sisterTransform (coefficients c r s) q alpha ∧
      0 < crossTransform (coefficients c r s) q := by
  exact LogDetAnomalies.physical_transforms_positive c r hs hq0 hq1 ha0 ha1

theorem jc_determinant (x : ℝ) : Matrix.det (jcMatrix x) = x ^ 3 / 256 := by
  exact LogDetAnomalies.jc_determinant x

theorem jc_logdet (x : ℝ) (hx : 0 < x) : populationLogDet x = jcDistance x := by
  exact LogDetAnomalies.jc_logdet x hx

theorem jc_order_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    jcDistance y < jcDistance x ↔ x < y := by
  exact LogDetAnomalies.jc_order_iff hx hy

theorem network_anomaly_iff (c : Clock) (r : Rates) {s q alpha : ℝ}
    (hs : 0 < s) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1) :
    let p := coefficients c r s
    populationLogDet (crossTransform p q) < populationLogDet (sisterTransform p q alpha) ↔
      contrast (endpoint0 p) (endpoint1 p) ((1 - alpha) * curvature p) q < 0 := by
  exact LogDetAnomalies.network_anomaly_iff c r hs hq0 hq1 ha0 ha1

theorem uniform_contrast_bound {e0 e1 k gap eps alpha budget q : ℝ}
    (hg : 0 < gap) (heps0 : 0 < eps) (heps1 : eps < 1 / 2)
    (ha0 : 0 ≤ alpha) (ha1 : alpha < 1) (hq0 : eps ≤ q) (hq1 : q ≤ 1 - eps)
    (he0 : e0 ≤ budget) (he1 : e1 ≤ budget)
    (hk : (1 - budget) * gap ≤ k) (hhalf : budget ≤ 1 / 2)
    (hbudget : budget ≤ (1 - alpha) * gap * eps * (1 - eps) / 4) :
    contrast e0 e1 ((1 - alpha) * k) q ≤
      -((1 - alpha) * gap * eps * (1 - eps)) / 4 := by
  exact LogDetAnomalies.uniform_contrast_bound hg heps0 heps1 ha0 ha1 hq0 hq1 he0 he1 hk hhalf hbudget

theorem network_uniform_interval (c : Clock) (r : Rates) {s eps alpha : ℝ}
    (hs : 0 < s) (heps0 : 0 < eps) (heps1 : eps < 1 / 2)
    (ha0 : 0 ≤ alpha) (ha1 : alpha < 1)
    (hhalf : branchBudget c r ≤ 1 / 2)
    (hbudget : branchBudget c r ≤ (1 - alpha) *
      ((coefficients c r s).C - (coefficients c r s).O) * eps * (1 - eps) / 4) :
    ∀ q : ℝ, eps ≤ q → q ≤ 1 - eps →
      populationLogDet (crossTransform (coefficients c r s) q) <
        populationLogDet (sisterTransform (coefficients c r s) q alpha) := by
  exact LogDetAnomalies.network_uniform_interval c r hs heps0 heps1 ha0 ha1 hhalf hbudget

theorem arbitrary_conditional_coverage (c : Clock) {s shared ancestral eps alpha : ℝ}
    (hs : 0 < s) (hshared : 0 < shared) (hancestral : 0 < ancestral)
    (heps0 : 0 < eps) (heps1 : eps < 1 / 2) (ha0 : 0 ≤ alpha) (ha1 : alpha < 1) :
    ∃ r : Rates, r.shared = shared ∧ r.ancestral = ancestral ∧
      r.stem = r.donor ∧ r.stem = r.native ∧
      (∀ q : ℝ, eps ≤ q → q ≤ 1 - eps →
        populationLogDet (crossTransform (coefficients c r s) q) <
          populationLogDet (sisterTransform (coefficients c r s) q alpha)) := by
  exact LogDetAnomalies.arbitrary_conditional_coverage c hs hshared hancestral heps0 heps1 ha0 ha1

theorem network_zone_exists_iff (c : Clock) (r : Rates) {s alpha : ℝ}
    (hs : 0 < s) (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1) :
    let p := coefficients c r s
    (∃ q : ℝ, 0 < q ∧ q < 1 ∧
      populationLogDet (crossTransform p q) < populationLogDet (sisterTransform p q alpha)) ↔
      alpha < criticalCorrelation (endpoint0 p) (endpoint1 p) (curvature p) := by
  exact LogDetAnomalies.network_zone_exists_iff c r hs ha0 ha1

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
  exact LogDetAnomalies.network_interval c r hs ha0 ha1 hq0 hq1 hzone

theorem network_common_inheritance (c : Clock) (r : Rates) {s q : ℝ}
    (hs : 0 < s) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ¬populationLogDet (crossTransform (coefficients c r s) q) <
      populationLogDet (sisterTransform (coefficients c r s) q 1) := by
  exact LogDetAnomalies.network_common_inheritance c r hs hq0 hq1

end LogDetAnomaliesChallenge
