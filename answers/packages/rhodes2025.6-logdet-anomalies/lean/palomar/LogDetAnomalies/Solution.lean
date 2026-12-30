module

public import LogDetAnomalies.Main
public import LogDetAnomalies.Simultaneous
public import LogDetAnomalies.Search

@[expose] public section
namespace LogDetAnomaliesChallenge
open LogDetAnomalies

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

theorem correlation_monotone {e0 e1 k q a b : ℝ}
    (hk : 0 ≤ k) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hab : a ≤ b) :
    contrast e0 e1 ((1 - a) * k) q ≤ contrast e0 e1 ((1 - b) * k) q := by
  exact LogDetAnomalies.correlation_monotone hk hq0 hq1 hab

theorem network_zone_exists_iff (c : Clock) (r : Rates) {s alpha : ℝ}
    (hs : 0 < s) (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1) :
    let p := coefficients c r s
    (∃ q : ℝ, 0 < q ∧ q < 1 ∧
      populationLogDet (crossTransform p q) < populationLogDet (sisterTransform p q alpha)) ↔
      alpha < criticalCorrelation (endpoint0 p) (endpoint1 p) (curvature p) := by
  exact LogDetAnomalies.network_zone_exists_iff c r hs ha0 ha1

theorem network_common_inheritance (c : Clock) (r : Rates) {s q : ℝ}
    (hs : 0 < s) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ¬populationLogDet (crossTransform (coefficients c r s) q) <
      populationLogDet (sisterTransform (coefficients c r s) q 1) := by
  exact LogDetAnomalies.network_common_inheritance c r hs hq0 hq1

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

theorem path_bounds {E : Type*} [DecidableEq E] (a b k : E → ℝ) (s O R : ℝ)
    (hs : 0 < s) (hk : ∀ e, 0 < k e) (hO : 0 < O) (hR : O ≤ Real.exp (-s * R))
    (t : ℝ) (ht : 0 ≤ t) (V : Finset E) (L : List E) (hl : chronological a b R t L) :
    O ≤ pathValue a b k s O V L ∧ pathValue a b k s O V L ≤ Real.exp (-s * t) := by
  exact LogDetAnomalies.path_bounds a b k s O R hs hk hO hR t ht V L hl

theorem path_comparison {E : Type*} [DecidableEq E] (a b k : E → ℝ) (s O R : ℝ)
    (hs : 0 < s) (hk : ∀ e, 0 < k e) (hO : 0 < O) (hR : O ≤ Real.exp (-s * R))
    (t : ℝ) (ht : 0 ≤ t) (V W : Finset E) (L : List E) (hl : chronological a b R t L)
    (sub : ∀ e ∈ L, e ∈ V → e ∈ W) :
    pathValue a b k s O V L ≤ pathValue a b k s O W L := by
  exact LogDetAnomalies.path_comparison a b k s O R hs hk hO hR t ht V W L hl sub

theorem path_estimate {E : Type*} [DecidableEq E] (a b : E → ℝ) (e : E)
    (s O R u l : ℝ) (hs : 0 < s) (hu : 0 < u) (hlow : 0 < l)
    (hO : 0 < O) (hR : O ≤ Real.exp (-s * R))
    (t : ℝ) (ht : 0 ≤ t) (V : Finset E) (L : List E)
    (hl : chronological a b R t L) (hn : L.Nodup) :
    let ref := if e ∈ L ∧ e ∈ V then stage s u (a e) (b e) O else O
    ref ≤ pathValue a b (boost e u l) s O V L ∧
      pathValue a b (boost e u l) s O V L ≤ ref + l*(R-t) := by
  exact LogDetAnomalies.path_estimate a b e s O R u l hs hu hlow hO hR t ht V L hl hn

theorem mean_estimate {E I : Type*} [DecidableEq E] [Fintype I]
    (a b : E → ℝ) (e : E) (s O R u l : ℝ)
    (hs : 0 < s) (hu : 0 < u) (hlow : 0 < l)
    (hO : 0 < O) (hR : O ≤ Real.exp (-s * R))
    (w : I → ℝ) (hw : Distribution w)
    (A : I → List E) (V : I → Finset E)
    (hl : ∀ i, chronological a b R 0 (A i)) (hn : ∀ i, (A i).Nodup) :
    let ref := O + hitMass w A V e * (stage s u (a e) (b e) O - O)
    ref ≤ meanValue a b (boost e u l) s O w A V ∧
      meanValue a b (boost e u l) s O w A V ≤ ref + l*R := by
  exact LogDetAnomalies.mean_estimate a b e s O R u l hs hu hlow hO hR w hw A V hl hn

theorem mean_positive {E I : Type*} [DecidableEq E] [Fintype I]
    (a b k : E → ℝ) (s O R : ℝ) (hs : 0 < s) (hk : ∀ e, 0 < k e)
    (hO : 0 < O) (hR : O ≤ Real.exp (-s * R))
    (w : I → ℝ) (hw : Distribution w)
    (A : I → List E) (V : I → Finset E)
    (hl : ∀ i, chronological a b R 0 (A i)) :
    0 < meanValue a b k s O w A V := by
  exact LogDetAnomalies.mean_positive a b k s O R hs hk hO hR w hw A V hl

theorem mean_order {E I : Type*} [DecidableEq E] [Fintype I]
    (a b k : E → ℝ) (s O R : ℝ) (hs : 0 < s) (hk : ∀ e, 0 < k e)
    (hO : 0 < O) (hR : O ≤ Real.exp (-s * R))
    (w : I → ℝ) (hw : Distribution w)
    (A : I → List E) (B C : I → Finset E)
    (hl : ∀ i, chronological a b R 0 (A i))
    (sub : ∀ i, 0 < w i → ∀ e ∈ A i, e ∈ C i → e ∈ B i) :
    populationLogDet (meanValue a b k s O w A B) ≤
      populationLogDet (meanValue a b k s O w A C) := by
  exact LogDetAnomalies.mean_order a b k s O R hs hk hO hR w hw A B C hl sub

theorem edge_reversal {E I : Type*} [DecidableEq E] [Fintype I]
    (a b : E → ℝ) (e : E) (s O R : ℝ) (hs : 0 < s)
    (ha : 0 ≤ a e) (hab : a e < b e) (hbr : b e ≤ R)
    (hO : 0 < O) (hR : O ≤ Real.exp (-s * R))
    (w : I → ℝ) (hw : Distribution w) (A : I → List E) (B C : I → Finset E)
    (hl : ∀ i, chronological a b R 0 (A i)) (hn : ∀ i, (A i).Nodup)
    (gap : hitMass w A B e < hitMass w A C e) :
    ∃ k : E → ℝ, (∀ f, 0 < k f) ∧
      populationLogDet (meanValue a b k s O w A C) <
      populationLogDet (meanValue a b k s O w A B) := by
  exact LogDetAnomalies.edge_reversal a b e s O R hs ha hab hbr hO hR w hw A B C hl hn gap

theorem pointer_change {H : Type*} (level : H → ℕ) (parent : H → Bool → H)
    (hit : (H → Bool) → H → Prop) (ok : routed level parent hit)
    (s t : H → Bool) (v : H) (agree : ∀ w, w ≠ v → s w = t w)
    (success : hit t v) (x : H) (h : hit s x) : hit t x := by
  exact LogDetAnomalies.pointer_change level parent hit ok s t v agree success x h

theorem splice_pointers {H : Type*} [DecidableEq H] (level : H → ℕ)
    (parent : H → Bool → H) (hit : (H → Bool) → H → Prop)
    (ok : routed level parent hit) (α : H → ℝ)
    (s t : H → Bool) (fixed : ∀ h, α h = 1 → s h = t h) (v : H) (hv : hit t v) :
    ∃ (s' : H → Bool) (D : Finset H),
      (∀ h, α h = 1 → s' h = t h) ∧ (∀ h ∈ D, s' h = t h) ∧
      (∀ w, hit s w → hit s' w) ∧ (∀ z : H → Bool, (∀ h ∈ D, z h = t h) → hit z v) := by
  exact LogDetAnomalies.splice_pointers level parent hit ok α s t fixed v hv

theorem route_splice {E H : Type*} [DecidableEq E] [DecidableEq H]
    (α : H → ℝ) (A : (H → Bool) → List E) (C : (H → Bool) → Finset E)
    (ok : routeTable A C) : canSplice α A C := by
  exact LogDetAnomalies.route_splice α A C ok

theorem law_nonneg {p α : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (ha : α ∈ Set.Icc (0:ℝ) 1) (x : Bool × Bool) :
    0 ≤ localLaw p α x := by
  exact LogDetAnomalies.law_nonneg hp ha x

theorem switch_distribution {H : Type*} [Fintype H] [DecidableEq H] (p α : H → ℝ)
    (hp : ∀ h, p h ∈ Set.Icc (0:ℝ) 1) (ha : ∀ h, α h ∈ Set.Icc (0:ℝ) 1) :
    Distribution (switchProb p α) := by
  exact LogDetAnomalies.switch_distribution p α hp ha

theorem switch_allowed {H : Type*} [Fintype H] (p α : H → ℝ) (x : Draw H)
    (pos : 0 < switchProb p α x) : allowed α x := by
  exact LogDetAnomalies.switch_allowed p α x pos

theorem forced_hit {E H : Type*} [DecidableEq E] [Fintype H] [DecidableEq H]
    (p α : H → ℝ) (hp : ∀ h, p h ∈ Set.Icc (0:ℝ) 1)
    (ha : ∀ h, α h ∈ Set.Icc (0:ℝ) 1)
    (A : (H → Bool) → List E) (B C : (H → Bool) → Finset E)
    (e : E) (x : Draw H)
    (hx : 0 < switchProb p α x) (hA : e ∈ A (firstSwitch x)) (hB : e ∉ B (secondSwitch x))
    (hC : ∀ y, 0 < switchProb p α y → e ∈ C (secondSwitch y)) :
    hitMass (switchProb p α) (A ∘ firstSwitch) (B ∘ secondSwitch) e <
      hitMass (switchProb p α) (A ∘ firstSwitch) (C ∘ secondSwitch) e := by
  exact LogDetAnomalies.forced_hit p α hp ha A B C e x hx hA hB hC

theorem face_gap {E H : Type*} [DecidableEq E] [Fintype H] [DecidableEq H]
    (α : H → ℝ) (ha : ∀ h, α h ∈ Set.Icc (0:ℝ) 1)
    (A : (H → Bool) → List E) (B C : (H → Bool) → Finset E)
    (sp : canSplice α A C) (wit : witness α A B C) :
    ∃ (e : E) (p : H → ℝ), (∀ h, p h ∈ Set.Icc (0:ℝ) 1) ∧
      hitMass (switchProb p α) (A ∘ firstSwitch) (B ∘ secondSwitch) e <
      hitMass (switchProb p α) (A ∘ firstSwitch) (C ∘ secondSwitch) e := by
  exact LogDetAnomalies.face_gap α ha A B C sp wit

theorem hit_continuous {E H : Type*} [DecidableEq E] [Fintype H] [DecidableEq H]
    (α : H → ℝ) (A : Draw H → List E) (V : Draw H → Finset E) (e : E) :
    Continuous (fun p : H → ℝ => hitMass (switchProb p α) A V e) := by
  exact LogDetAnomalies.hit_continuous α A V e

theorem interior_gap {E H : Type*} [DecidableEq E] [Fintype H] [DecidableEq H]
    (α : H → ℝ) (ha : ∀ h, α h ∈ Set.Icc (0:ℝ) 1)
    (A : (H → Bool) → List E) (B C : (H → Bool) → Finset E)
    (sp : canSplice α A C) (wit : witness α A B C) :
    ∃ (e : E) (p : H → ℝ), (∀ h, p h ∈ Set.Ioo (0:ℝ) 1) ∧
      hitMass (switchProb p α) (A ∘ firstSwitch) (B ∘ secondSwitch) e <
      hitMass (switchProb p α) (A ∘ firstSwitch) (C ∘ secondSwitch) e := by
  exact LogDetAnomalies.interior_gap α ha A B C sp wit

theorem structure_iff {E H : Type*} [DecidableEq E] [Fintype H] [DecidableEq H]
    (a b : E → ℝ) (s R z : ℝ) (hs : 0 < s) (hz : 0 < z)
    (he : ∀ e, 0 ≤ a e ∧ a e < b e ∧ b e ≤ R)
    (α : H → ℝ) (ha : ∀ h, α h ∈ Set.Icc (0:ℝ) 1)
    (A : (H → Bool) → List E) (B C : (H → Bool) → Finset E)
    (hl : ∀ t, chronological a b R 0 (A t)) (hn : ∀ t, (A t).Nodup)
    (sp : canSplice α A C) :
    witness α A B C ↔
      ∃ (p : H → ℝ) (k : E → ℝ), (∀ h, p h ∈ Set.Ioo (0:ℝ) 1) ∧
        (∀ e, 0 < k e) ∧
        populationLogDet (meanValue a b k s (rootTransform s z R)
          (switchProb p α) (A ∘ firstSwitch) (C ∘ secondSwitch)) <
        populationLogDet (meanValue a b k s (rootTransform s z R)
          (switchProb p α) (A ∘ firstSwitch) (B ∘ secondSwitch)) := by
  exact LogDetAnomalies.structure_iff a b s R z hs hz he α ha A B C hl hn sp

theorem common_obstruction {E H : Type*} [DecidableEq E]
    (A : (H → Bool) → List E) (B C : (H → Bool) → Finset E)
    (absent : ∀ t, ∀ e ∈ A t, e ∈ C t → e ∈ B t) :
    ¬ witness (fun _ => 1) A B C := by
  exact LogDetAnomalies.common_obstruction A B C absent

theorem network_structure_iff {E H : Type*} [DecidableEq E] [Fintype H] [DecidableEq H]
    (a b : E → ℝ) (s R z : ℝ) (hs : 0 < s) (hz : 0 < z)
    (he : ∀ e, 0 ≤ a e ∧ a e < b e ∧ b e ≤ R)
    (α : H → ℝ) (ha : ∀ h, α h ∈ Set.Icc (0:ℝ) 1)
    (A : (H → Bool) → List E) (B C : (H → Bool) → Finset E)
    (hl : ∀ t, chronological a b R 0 (A t)) (hn : ∀ t, (A t).Nodup)
    (table : routeTable A C) :
    witness α A B C ↔
      ∃ (p : H → ℝ) (k : E → ℝ), (∀ h, p h ∈ Set.Ioo (0:ℝ) 1) ∧
        (∀ e, 0 < k e) ∧
        populationLogDet (meanValue a b k s (rootTransform s z R)
          (switchProb p α) (A ∘ firstSwitch) (C ∘ secondSwitch)) <
        populationLogDet (meanValue a b k s (rootTransform s z R)
          (switchProb p α) (A ∘ firstSwitch) (B ∘ secondSwitch)) := by
  exact LogDetAnomalies.network_structure_iff a b s R z hs hz he α ha A B C hl hn table

theorem coordinate_order {E I : Type*} [DecidableEq E] [Fintype I]
    (a b k : E → ℝ) (s O R : ℝ) (hs : 0 < s) (hk : ∀ e, 0 < k e)
    (hO : 0 < O) (hR : O ≤ Real.exp (-s * R))
    (w : I → ℝ) (hw : Distribution w)
    (A : I → List E) (B C : I → Finset E)
    (hl : ∀ i, chronological a b R 0 (A i))
    (sub : ∀ i, 0 < w i → ∀ e ∈ A i, e ∈ C i → e ∈ B i) :
    meanValue a b k s O w A C ≤ meanValue a b k s O w A B := by
  exact LogDetAnomalies.coordinate_order a b k s O R hs hk hO hR w hw A B C hl sub

theorem joint_rates {E I J : Type*} [DecidableEq E] [Fintype I] [Fintype J] [Nonempty J]
    (a b : E → ℝ) (e : E) (s O : J → ℝ) (R : ℝ) (hs : ∀ j, 0 < s j)
    (ha : 0 ≤ a e) (hab : a e < b e) (hbr : b e ≤ R)
    (hO : ∀ j, 0 < O j) (hR : ∀ j, O j ≤ Real.exp (-s j * R))
    (w : I → ℝ) (hw : Distribution w) (A : I → List E) (B C : I → Finset E)
    (hl : ∀ i, chronological a b R 0 (A i)) (hn : ∀ i, (A i).Nodup)
    (gap : hitMass w A B e < hitMass w A C e) :
    ∃ k : E → ℝ, (∀ f, 0 < k f) ∧ ∀ j,
      meanValue a b k (s j) (O j) w A B < meanValue a b k (s j) (O j) w A C := by
  exact LogDetAnomalies.joint_rates a b e s O R hs ha hab hbr hO hR w hw A B C hl hn gap

theorem minor_comparison {J M : Type*} [Fintype M] (terms : M → Finset J) (c : M → ℝ)
    (hn : ∀ m, 0 ≤ c m) (active : ∃ m, 0 < c m ∧ (terms m).Nonempty)
    (X Y : J → ℝ) (pos : ∀ j, 0 < X j) :
    let F (V : J → ℝ) := ∑ m, c m * ∏ j ∈ terms m, V j
    0 < F X ∧ ((∀ j, X j ≤ Y j) → F X ≤ F Y) ∧ ((∀ j, X j < Y j) → F X < F Y) := by
  exact LogDetAnomalies.minor_comparison terms c hn active X Y pos

theorem mixture_structure_iff {E H J M : Type*} [DecidableEq E] [Fintype H] [DecidableEq H]
    [Fintype J] [Nonempty J] [Fintype M] (terms : M → Finset J) (c : M → ℝ)
    (hn : ∀ m, 0 ≤ c m) (active : ∃ m, 0 < c m ∧ (terms m).Nonempty)
    (a b : E → ℝ) (s : J → ℝ) (R z : ℝ) (hs : ∀ j, 0 < s j) (hz : 0 < z)
    (he : ∀ e, 0 ≤ a e ∧ a e < b e ∧ b e ≤ R)
    (α : H → ℝ) (ha : ∀ h, α h ∈ Set.Icc (0:ℝ) 1)
    (A : (H → Bool) → List E) (B C : (H → Bool) → Finset E)
    (hl : ∀ t, chronological a b R 0 (A t)) (nd : ∀ t, (A t).Nodup)
    (table : routeTable A C) :
    let F (p : H → ℝ) (k : E → ℝ) (V : (H → Bool) → Finset E) :=
      ∑ m, c m * ∏ j ∈ terms m, meanValue a b k (s j) (rootTransform (s j) z R)
          (switchProb p α) (A ∘ firstSwitch) (V ∘ secondSwitch)
    witness α A B C ↔ ∃ (p : H → ℝ) (k : E → ℝ),
      (∀ h, p h ∈ Set.Ioo (0:ℝ) 1) ∧ (∀ e, 0 < k e) ∧ F p k B < F p k C := by
  exact LogDetAnomalies.mixture_structure_iff terms c hn active a b s R z hs hz he α ha A B C hl nd table

theorem inheritance_slice {H : Type*} [Fintype H] [DecidableEq H]
    (p α : H → ℝ) (h : H) (f : Draw H → ℝ) (q : ℝ) :
    let Y (t : ℝ) := ∑ x, switchProb (Function.update p h t) α x * f x
    Y q = contrast (Y 0) (Y 1) (2*Y 0 + 2*Y 1 - 4*Y (1/2)) q := by
  exact LogDetAnomalies.inheritance_slice p α h f q

theorem slice_distance {E H : Type*} [DecidableEq E] [Fintype H] [DecidableEq H]
    (a b k : E → ℝ) (s O R : ℝ) (hs : 0 < s) (hk : ∀ e, 0 < k e)
    (hO : 0 < O) (hR : O ≤ Real.exp (-s * R)) (A : Draw H → List E)
    (B C : Draw H → Finset E) (hl : ∀ i, chronological a b R 0 (A i))
    (p α : H → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (ha : ∀ i, α i ∈ Set.Icc (0:ℝ) 1) (h : H) (q : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    let F (V : Draw H → Finset E) (t : ℝ) :=
      meanValue a b k s O (switchProb (Function.update p h t) α) A V
    let Y (t : ℝ) := F B t - F C t
    populationLogDet (F C q) < populationLogDet (F B q) ↔
      contrast (Y 0) (Y 1) (2*Y 0+2*Y 1-4*Y (1/2)) q < 0 := by
  exact LogDetAnomalies.slice_distance a b k s O R hs hk hO hR A B C hl p α hp ha h q hq

theorem strict_path {E : Type*} [DecidableEq E] (a b k : E → ℝ) (s O R : ℝ)
    (hs : 0 < s) (hk : ∀ e, 0 < k e) (hO : 0 < O) (hR : O ≤ Real.exp (-s * R))
    (t : ℝ) (ht : 0 ≤ t) (V W : Finset E) (L : List E) (hl : chronological a b R t L)
    (sub : ∀ e ∈ L, e ∈ V → e ∈ W) (extra : ∃ e ∈ L, e ∈ W ∧ e ∉ V) :
    pathValue a b k s O V L < pathValue a b k s O W L := by
  exact LogDetAnomalies.strict_path a b k s O R hs hk hO hR t ht V W L hl sub extra

theorem corner_mean {E H : Type*} [DecidableEq E] [Fintype H] [DecidableEq H]
    (a b k : E → ℝ) (s O : ℝ) (A : (H → Bool) → List E) (V : (H → Bool) → Finset E)
    (t : H → Bool) (α : H → ℝ) :
    meanValue a b k s O (switchProb (fun h => if t h then 1 else 0) α)
      (A ∘ firstSwitch) (V ∘ secondSwitch) = pathValue a b k s O (V t) (A t) := by
  exact LogDetAnomalies.corner_mean a b k s O A V t α

theorem path_continuous {E : Type*} [DecidableEq E] (a b : E → ℝ) (s O : ℝ)
    (hs : 0 < s) (V : Finset E) (L : List E) (k : E → ℝ) (hk : ∀ e, 0 < k e) :
    ContinuousAt (fun u => pathValue a b u s O V L) k := by
  exact LogDetAnomalies.path_continuous a b s O hs V L k hk

theorem score_continuous {E H J M : Type*} [DecidableEq E] [Fintype H] [DecidableEq H]
    [Fintype M] (terms : M → Finset J) (c : M → ℝ)
    (a b : E → ℝ) (s : J → ℝ) (R z : ℝ) (α : H → ℝ)
    (A : (H → Bool) → List E) (V : (H → Bool) → Finset E)
    (hs : ∀ j, 0 < s j) (u : Parameters H E) (hk : ∀ e, 0 < u.2 e) :
    ContinuousAt (detScore terms c a b s R z α A V) u := by
  exact LogDetAnomalies.score_continuous terms c a b s R z α A V hs u hk

theorem zone_open {E H : Type*} [Fintype H] [Fintype E]
    (f g : Parameters H E → ℝ)
    (cf : ∀ u, (∀ e, 0 < u.2 e) → ContinuousAt f u)
    (cg : ∀ u, (∀ e, 0 < u.2 e) → ContinuousAt g u) :
    IsOpen {u | u ∈ domain H E ∧ f u < g u} := by
  exact LogDetAnomalies.zone_open f g cf cg

theorem supported_zone {E H : Type*} [Fintype E] [Fintype H]
    (f g : Parameters H E → ℝ)
    (cf : ∀ u, (∀ e, 0 < u.2 e) → ContinuousAt f u)
    (cg : ∀ u, (∀ e, 0 < u.2 e) → ContinuousAt g u)
    (μ : MeasureTheory.Measure (Parameters H E))
    (full : ∀ U : Set (Parameters H E), IsOpen U → U.Nonempty → U ⊆ domain H E → 0 < μ U) :
    (∃ u ∈ domain H E, f u < g u) ↔ 0 < μ {u | u ∈ domain H E ∧ f u < g u} := by
  exact LogDetAnomalies.supported_zone f g cf cg μ full

theorem interior_strict {E H : Type*} [Fintype E] [Fintype H]
    (f g : Parameters H E → ℝ) (p : H → ℝ) (k : E → ℝ)
    (hp : ∀ h, p h ∈ Set.Icc (0:ℝ) 1) (hk : ∀ e, 0 < k e)
    (cf : ContinuousAt f (p,k)) (cg : ContinuousAt g (p,k)) (lt : f (p,k) < g (p,k)) :
    ∃ u ∈ domain H E, f u < g u := by
  exact LogDetAnomalies.interior_strict f g p k hp hk cf cg lt

theorem positive_anomaly_iff {E H J M : Type*} [DecidableEq E] [Fintype H] [DecidableEq H]
    [Fintype E] [Fintype J] [Nonempty J] [Fintype M] (terms : M → Finset J) (c : M → ℝ)
    (hn : ∀ m, 0 ≤ c m) (active : ∃ m, 0 < c m ∧ (terms m).Nonempty)
    (a b : E → ℝ) (s : J → ℝ) (R z : ℝ) (hs : ∀ j, 0 < s j) (hz : 0 < z)
    (he : ∀ e, 0 ≤ a e ∧ a e < b e ∧ b e ≤ R)
    (α : H → ℝ) (ha : ∀ h, α h ∈ Set.Icc (0:ℝ) 1)
    (A : (H → Bool) → List E) (B C : (H → Bool) → Finset E)
    (hl : ∀ t, chronological a b R 0 (A t)) (nd : ∀ t, (A t).Nodup)
    (table : routeTable A C)
    (μ : MeasureTheory.Measure (Parameters H E))
    (full : ∀ U : Set (Parameters H E), IsOpen U → U.Nonempty → U ⊆ domain H E → 0 < μ U) :
    witness α A B C ↔ 0 < μ {u | u ∈ domain H E ∧
      detScore terms c a b s R z α A B u < detScore terms c a b s R z α A C u} := by
  exact LogDetAnomalies.positive_anomaly_iff terms c hn active a b s R z hs hz he α ha A B C hl nd table μ full

theorem positive_reverse {E H J M : Type*} [DecidableEq E] [Fintype H] [DecidableEq H]
    [Fintype E] [Fintype M] (terms : M → Finset J) (c : M → ℝ)
    (hn : ∀ m, 0 ≤ c m) (active : ∃ m, 0 < c m ∧ (terms m).Nonempty)
    (a b : E → ℝ) (s : J → ℝ) (R z : ℝ) (hs : ∀ j, 0 < s j) (hz : 0 < z)
    (α : H → ℝ)
    (A : (H → Bool) → List E) (B C : (H → Bool) → Finset E)
    (t : H → Bool) (hl : chronological a b R 0 (A t))
    (sub : ∀ e ∈ A t, e ∈ C t → e ∈ B t) (extra : ∃ e ∈ A t, e ∈ B t ∧ e ∉ C t)
    (μ : MeasureTheory.Measure (Parameters H E))
    (full : ∀ U : Set (Parameters H E), IsOpen U → U.Nonempty → U ⊆ domain H E → 0 < μ U) :
    0 < μ {u | u ∈ domain H E ∧
      detScore terms c a b s R z α A C u < detScore terms c a b s R z α A B u} := by
  exact LogDetAnomalies.positive_reverse terms c hn active a b s R z hs hz α A B C t hl sub extra μ full

theorem traces_before {H : Type*} (r : H → ℕ) (up : H → Bool → H)
    (use : (H → Bool) → H → H × H → Prop) (ok : traces r up use) (t : H → Bool)
    (e : H × H) (x : H) (hx : use t x e) : r e.1 ≤ r x := by
  exact LogDetAnomalies.traces_before r up use ok t e x hx

theorem traces_below {H : Type*} (r : H → ℕ) (up : H → Bool → H)
    (use : (H → Bool) → H → H × H → Prop) (ok : traces r up use)
    (t u : H → Bool) (v : H) (eq : ∀ x, x ≠ v → t x = u x)
    (e : H × H) (x : H) (hx : r x < r v) : use t x e ↔ use u x e := by
  exact LogDetAnomalies.traces_below r up use ok t u v eq e x hx

theorem search_step {H : Type*} [DecidableEq H] (r : H → ℕ) (up : H → Bool → H)
    (use : (H → Bool) → H → H × H → Prop) (ok : traces r up use)
    (α : H → ℝ) (a b c v : H) (hv : 0 < r v)
    (ha : a = v ∨ r a < r v) (hb : b = v ∨ r b < r v) (hc : c = v ∨ r c < r v) :
    attainable α use a b c ↔ ∃ d f : Bool, (α v = 1 → d = f) ∧
      ((a = v ∧ c = v ∧ b ≠ v ∧ up v d = up v f) ∨
      attainable α use (advance up v d a) (advance up v f b) (advance up v f c)) := by
  exact LogDetAnomalies.search_step r up use ok α a b c v hv ha hb hc

theorem strict_average {I : Type*} [Fintype I] (w X Y : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (le : ∀ i, 0 < w i → X i ≤ Y i)
    (lt : ∃ i, 0 < w i ∧ X i < Y i) :
    ∑ i, w i * X i < ∑ i, w i * Y i := by
  exact LogDetAnomalies.strict_average w X Y hw le lt

theorem diagonal_mass {H : Type*} [Fintype H] (p α : H → ℝ)
    (ha : ∀ h, α h ∈ Set.Icc (0:ℝ) 1) (t : H → Bool)
    (hp : ∀ h, 0 < profile (p h) (t h)) :
    0 < switchProb p α (fun h => (t h,t h)) := by
  exact LogDetAnomalies.diagonal_mass p α ha t hp

theorem two_comparisons {E H : Type*} [Fintype E] [Fintype H]
    (f g h : Parameters H E → ℝ)
    (cf : ∀ u, (∀ e, 0 < u.2 e) → ContinuousAt f u)
    (cg : ∀ u, (∀ e, 0 < u.2 e) → ContinuousAt g u)
    (ch : ∀ u, (∀ e, 0 < u.2 e) → ContinuousAt h u)
    (p : H → ℝ) (k : E → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (hk : ∀ e, 0 < k e)
    (fg : f (p,k) < g (p,k)) (fh : f (p,k) < h (p,k))
    (μ : MeasureTheory.Measure (Parameters H E))
    (full : ∀ U : Set (Parameters H E), IsOpen U → U.Nonempty → U ⊆ domain H E → 0 < μ U) :
    0 < μ {u | u ∈ domain H E ∧ f u < g u ∧ f u < h u} := by
  exact LogDetAnomalies.two_comparisons f g h cf cg ch p k hp hk fg fh μ full

end LogDetAnomaliesChallenge
