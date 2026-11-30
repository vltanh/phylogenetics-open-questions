import Mathlib

/-! Definitions shared verbatim with the independent Palomar challenge. -/
noncomputable section
open MeasureTheory

namespace LogDetAnomalies

/-- Backward-time ages, all measured in a single clock. -/
structure Clock where
  tau : ℝ
  hybrid : ℝ
  donor : ℝ
  root : ℝ
  tau_pos : 0 < tau
  tau_hybrid : tau < hybrid
  hybrid_donor : hybrid < donor
  donor_root : donor < root

structure Rates where
  stem : ℝ
  donor : ℝ
  native : ℝ
  shared : ℝ
  ancestral : ℝ
  stem_pos : 0 < stem
  donor_pos : 0 < donor
  native_pos : 0 < native
  shared_pos : 0 < shared
  ancestral_pos : 0 < ancestral

def survival (k a b : ℝ) : ℝ := Real.exp (-k * (b - a))

/-- Density of the first pair merger in a constant-rate population entered at age a. -/
def hazardDensity (k a t : ℝ) : ℝ := k * Real.exp (-k * (t - a))

/-- The discounted first-merger mass in a bounded population edge. -/
def early (s k a b : ℝ) : ℝ :=
  ∫ t in a..b, Real.exp (-s * t) * hazardDensity k a t

/-- First-merger recursion, with the older population already summarized by tail. -/
def stage (s k a b tail : ℝ) : ℝ := early s k a b + survival k a b * tail

def rootTransform (s k age : ℝ) : ℝ :=
  Real.exp (-s * age) * (k / (k + s))

structure Coefficients where
  B : ℝ
  v : ℝ
  D : ℝ
  N : ℝ
  C : ℝ
  O : ℝ

def coefficients (c : Clock) (r : Rates) (s : ℝ) : Coefficients :=
  let O := rootTransform s r.ancestral c.root
  let C := stage s r.shared c.donor c.root O
  { B := early s r.stem c.tau c.hybrid
    v := survival r.stem c.tau c.hybrid
    D := stage s r.donor c.hybrid c.donor C
    N := stage s r.native c.hybrid c.root O
    C := C
    O := O }

def branchBudget (c : Clock) (r : Rates) : ℝ :=
  r.stem * (c.hybrid - c.tau) + r.native * (c.root - c.hybrid) +
    r.donor * (c.donor - c.hybrid)

def totalLowDuration (c : Clock) : ℝ :=
  (c.hybrid - c.tau) + (c.root - c.hybrid) + (c.donor - c.hybrid)

def lowRates (low shared ancestral : ℝ)
    (hl : 0 < low) (hs : 0 < shared) (ha : 0 < ancestral) : Rates :=
  { stem := low, donor := low, native := low, shared := shared, ancestral := ancestral
    stem_pos := hl, donor_pos := hl, native_pos := hl, shared_pos := hs, ancestral_pos := ha }

def endpoint0 (p : Coefficients) : ℝ := p.B + p.v * p.N - p.O
def endpoint1 (p : Coefficients) : ℝ := p.B + p.v * p.D - p.C
def curvature (p : Coefficients) : ℝ := p.v * (p.D + p.N - 2 * p.O)

/-- Probability of either one of the two discordant parental routings. -/
def discordantRouting (q alpha : ℝ) : ℝ := (1 - alpha) * q * (1 - q)

def sisterTransform (p : Coefficients) (q alpha : ℝ) : ℝ :=
  let z := discordantRouting q alpha
  p.B + p.v * ((q - z) * p.D + (1 - q - z) * p.N + 2 * z * p.O)

def crossTransform (p : Coefficients) (q : ℝ) : ℝ := q * p.C + (1 - q) * p.O

/-- The JC distance equals population logDet with four equally frequent states. -/
def jcDistance (x : ℝ) : ℝ := -(3 / 4 : ℝ) * Real.log x

def jcMatrix (x : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => if i = j then (1 + 3 * x) / 16 else (1 - x) / 16

def populationLogDet (x : ℝ) : ℝ :=
  -(1 / 4 : ℝ) * (Real.log (Matrix.det (jcMatrix x)) - Real.log (1 / 256 : ℝ))

def contrast (e0 e1 h q : ℝ) : ℝ :=
  (1 - q) * e0 + q * e1 - h * q * (1 - q)

def threshold (e0 e1 : ℝ) : ℝ := (Real.sqrt e0 + Real.sqrt e1) ^ 2
def discriminant (e0 e1 h : ℝ) : ℝ := (h - e0 - e1) ^ 2 - 4 * e0 * e1
def lowerRoot (e0 e1 h : ℝ) : ℝ :=
  (h + e0 - e1 - Real.sqrt (discriminant e0 e1 h)) / (2 * h)
def upperRoot (e0 e1 h : ℝ) : ℝ :=
  (h + e0 - e1 + Real.sqrt (discriminant e0 e1 h)) / (2 * h)
def criticalCorrelation (e0 e1 k : ℝ) : ℝ := 1 - threshold e0 e1 / k

/-- Literal network vertices: 0=a, 1=b, 2=c, 3=cherry, 4=hybrid, 5=donor, 6=root. -/
def networkEdges : Finset (Fin 7 × Fin 7) :=
  {(6,5), (6,4), (5,2), (5,4), (4,3), (3,0), (3,1)}

def switchedParent (viaDonor : Bool) (x : Fin 7) : Fin 7 :=
  if x = 0 ∨ x = 1 then 3 else if x = 2 then 5 else if x = 3 then 4
  else if x = 4 then (if viaDonor then 5 else 6) else 6

def ancestor (viaDonor : Bool) (x y : Fin 7) : Prop :=
  ∃ n : Fin 7, ((switchedParent viaDonor)^[n.val]) y = x

def displaysPair (a b c : Fin 7) : Prop :=
  ∃ route : Bool, ∃ v : Fin 7,
    ancestor route v a ∧ ancestor route v b ∧ ¬ancestor route v c

end LogDetAnomalies

namespace LogDetAnomaliesChallenge

open LogDetAnomalies

theorem survival_bounds {k a b : ℝ} (hk : 0 < k) (hab : a < b) :
    0 < survival k a b ∧ survival k a b < 1 ∧
      1 - survival k a b ≤ k * (b - a) := by
  sorry

theorem hazard_mass (k a b : ℝ) :
    (∫ t in a..b, hazardDensity k a t) = 1 - survival k a b := by
  sorry

theorem early_closed {s k a b : ℝ} (hks : k + s ≠ 0) :
    early s k a b = Real.exp (-s * a) * (k / (k + s)) *
      (1 - Real.exp (-(k + s) * (b - a))) := by
  sorry

theorem early_bounds {s k a b : ℝ} (hs : 0 < s) (hk : 0 < k) (hab : a < b) :
    (1 - survival k a b) * Real.exp (-s * b) < early s k a b ∧
      early s k a b ≤ (1 - survival k a b) * Real.exp (-s * a) := by
  sorry

theorem stage_bounds {s k a b tail : ℝ} (hs : 0 < s) (hk : 0 < k)
    (ha : 0 ≤ a) (hab : a < b) (ht0 : 0 ≤ tail)
    (ht : tail ≤ Real.exp (-s * b)) :
    tail < stage s k a b tail ∧
      stage s k a b tail ≤ Real.exp (-s * a) ∧
      stage s k a b tail - tail ≤ k * (b - a) := by
  sorry

theorem root_bounds {s k age : ℝ} (hs : 0 < s) (hk : 0 < k) :
    0 < rootTransform s k age ∧ rootTransform s k age < Real.exp (-s * age) := by
  sorry

theorem physical_coefficients (c : Clock) (r : Rates) {s : ℝ} (hs : 0 < s) :
    let p := coefficients c r s
    0 < p.O ∧ p.O < p.C ∧ p.C < p.D ∧ p.O < p.N ∧
      p.C ≤ Real.exp (-s * c.donor) ∧
      p.D ≤ Real.exp (-s * c.hybrid) ∧
      p.N ≤ Real.exp (-s * c.hybrid) ∧
      0 < p.v ∧ p.v < 1 ∧
      0 < endpoint0 p ∧ 0 < endpoint1 p ∧ 0 < curvature p := by
  sorry

theorem physical_gain_bounds (c : Clock) (r : Rates) {s : ℝ} (hs : 0 < s) :
    let p := coefficients c r s
    endpoint0 p ≤ r.stem * (c.hybrid - c.tau) + r.native * (c.root - c.hybrid) ∧
    endpoint1 p ≤ r.stem * (c.hybrid - c.tau) + r.donor * (c.donor - c.hybrid) ∧
    (1 - r.stem * (c.hybrid - c.tau)) * (p.C - p.O) ≤ curvature p := by
  sorry

theorem routing_identity (p : Coefficients) (q alpha : ℝ) :
    sisterTransform p q alpha - crossTransform p q =
      contrast (endpoint0 p) (endpoint1 p) ((1 - alpha) * curvature p) q := by
  sorry

theorem square_decomposition {e0 e1 : ℝ} (he0 : 0 ≤ e0) (he1 : 0 ≤ e1)
    (h q : ℝ) :
    contrast e0 e1 h q = ((1 - q) * Real.sqrt e0 - q * Real.sqrt e1) ^ 2 +
      q * (1 - q) * (threshold e0 e1 - h) := by
  sorry

theorem no_zone_below_threshold {e0 e1 h q : ℝ}
    (he0 : 0 ≤ e0) (he1 : 0 ≤ e1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hh : h ≤ threshold e0 e1) : 0 ≤ contrast e0 e1 h q := by
  sorry

theorem zone_exists_iff {e0 e1 h : ℝ} (he0 : 0 < e0) (he1 : 0 < e1) :
    (∃ q : ℝ, 0 < q ∧ q < 1 ∧ contrast e0 e1 h q < 0) ↔ threshold e0 e1 < h := by
  sorry

theorem common_inheritance_positive {e0 e1 q : ℝ} (he0 : 0 < e0) (he1 : 0 < e1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : 0 < contrast e0 e1 0 q := by
  sorry

theorem correlation_threshold_iff {e0 e1 k alpha : ℝ} (hk : 0 < k) :
    threshold e0 e1 < (1 - alpha) * k ↔ alpha < criticalCorrelation e0 e1 k := by
  sorry

theorem discriminant_positive {e0 e1 h : ℝ} (he0 : 0 < e0) (he1 : 0 < e1)
    (hh : threshold e0 e1 < h) : 0 < discriminant e0 e1 h := by
  sorry

theorem root_factorization {e0 e1 h q : ℝ} (hh : h ≠ 0)
    (hd : 0 ≤ discriminant e0 e1 h) :
    contrast e0 e1 h q = h * (q - lowerRoot e0 e1 h) * (q - upperRoot e0 e1 h) := by
  sorry

theorem roots_inside {e0 e1 h : ℝ} (he0 : 0 < e0) (he1 : 0 < e1)
    (hh : threshold e0 e1 < h) :
    0 < lowerRoot e0 e1 h ∧ lowerRoot e0 e1 h < upperRoot e0 e1 h ∧
      upperRoot e0 e1 h < 1 := by
  sorry

theorem full_interval {e0 e1 h : ℝ} (he0 : 0 < e0) (he1 : 0 < e1)
    (hh : threshold e0 e1 < h) (q : ℝ) :
    contrast e0 e1 h q < 0 ↔ lowerRoot e0 e1 h < q ∧ q < upperRoot e0 e1 h := by
  sorry

theorem interval_width {e0 e1 h : ℝ} (hh : h ≠ 0) :
    upperRoot e0 e1 h - lowerRoot e0 e1 h = Real.sqrt (discriminant e0 e1 h) / h := by
  sorry

theorem correlation_monotone {e0 e1 k q a b : ℝ}
    (hk : 0 ≤ k) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hab : a ≤ b) :
    contrast e0 e1 ((1 - a) * k) q ≤ contrast e0 e1 ((1 - b) * k) q := by
  sorry

theorem literal_network_display :
    (∀ route : Bool, ∃ v : Fin 7,
      ancestor route v 0 ∧ ancestor route v 1 ∧ ¬ancestor route v 2) ∧
    ¬displaysPair 0 2 1 ∧ ¬displaysPair 1 2 0 := by
  sorry

theorem literal_network_edges :
    (∀ e ∈ networkEdges, e.2.val < e.1.val) ∧
    (∀ v : Fin 7,
      ((networkEdges.filter (fun e => e.2 = v)).card,
        (networkEdges.filter (fun e => e.1 = v)).card) =
      if v = 6 then (0,2) else if v = 4 then (2,1)
      else if v = 3 ∨ v = 5 then (1,2) else (1,0)) ∧
    (∀ v : Fin 7, ancestor true 6 v ∧ ancestor false 6 v) := by
  sorry

theorem routing_weights {q alpha : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1) :
    0 ≤ discordantRouting q alpha ∧ 0 ≤ q - discordantRouting q alpha ∧
      0 ≤ 1 - q - discordantRouting q alpha ∧
      (q - discordantRouting q alpha) + (1 - q - discordantRouting q alpha) +
        2 * discordantRouting q alpha = 1 := by
  sorry

theorem physical_transforms_positive (c : Clock) (r : Rates) {s q alpha : ℝ}
    (hs : 0 < s) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1) :
    0 < sisterTransform (coefficients c r s) q alpha ∧
      0 < crossTransform (coefficients c r s) q := by
  sorry

theorem jc_determinant (x : ℝ) : Matrix.det (jcMatrix x) = x ^ 3 / 256 := by
  sorry

theorem jc_logdet (x : ℝ) (hx : 0 < x) : populationLogDet x = jcDistance x := by
  sorry

theorem jc_order_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    jcDistance y < jcDistance x ↔ x < y := by
  sorry

theorem network_anomaly_iff (c : Clock) (r : Rates) {s q alpha : ℝ}
    (hs : 0 < s) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1) :
    let p := coefficients c r s
    populationLogDet (crossTransform p q) < populationLogDet (sisterTransform p q alpha) ↔
      contrast (endpoint0 p) (endpoint1 p) ((1 - alpha) * curvature p) q < 0 := by
  sorry

theorem uniform_contrast_bound {e0 e1 k gap eps alpha budget q : ℝ}
    (hg : 0 < gap) (heps0 : 0 < eps) (heps1 : eps < 1 / 2)
    (ha0 : 0 ≤ alpha) (ha1 : alpha < 1) (hq0 : eps ≤ q) (hq1 : q ≤ 1 - eps)
    (he0 : e0 ≤ budget) (he1 : e1 ≤ budget)
    (hk : (1 - budget) * gap ≤ k) (hhalf : budget ≤ 1 / 2)
    (hbudget : budget ≤ (1 - alpha) * gap * eps * (1 - eps) / 4) :
    contrast e0 e1 ((1 - alpha) * k) q ≤
      -((1 - alpha) * gap * eps * (1 - eps)) / 4 := by
  sorry

theorem network_uniform_interval (c : Clock) (r : Rates) {s eps alpha : ℝ}
    (hs : 0 < s) (heps0 : 0 < eps) (heps1 : eps < 1 / 2)
    (ha0 : 0 ≤ alpha) (ha1 : alpha < 1)
    (hhalf : branchBudget c r ≤ 1 / 2)
    (hbudget : branchBudget c r ≤ (1 - alpha) *
      ((coefficients c r s).C - (coefficients c r s).O) * eps * (1 - eps) / 4) :
    ∀ q : ℝ, eps ≤ q → q ≤ 1 - eps →
      populationLogDet (crossTransform (coefficients c r s) q) <
        populationLogDet (sisterTransform (coefficients c r s) q alpha) := by
  sorry

theorem arbitrary_conditional_coverage (c : Clock) {s shared ancestral eps alpha : ℝ}
    (hs : 0 < s) (hshared : 0 < shared) (hancestral : 0 < ancestral)
    (heps0 : 0 < eps) (heps1 : eps < 1 / 2) (ha0 : 0 ≤ alpha) (ha1 : alpha < 1) :
    ∃ r : Rates, r.shared = shared ∧ r.ancestral = ancestral ∧
      r.stem = r.donor ∧ r.stem = r.native ∧
      (∀ q : ℝ, eps ≤ q → q ≤ 1 - eps →
        populationLogDet (crossTransform (coefficients c r s) q) <
          populationLogDet (sisterTransform (coefficients c r s) q alpha)) := by
  sorry

theorem network_zone_exists_iff (c : Clock) (r : Rates) {s alpha : ℝ}
    (hs : 0 < s) (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1) :
    let p := coefficients c r s
    (∃ q : ℝ, 0 < q ∧ q < 1 ∧
      populationLogDet (crossTransform p q) < populationLogDet (sisterTransform p q alpha)) ↔
      alpha < criticalCorrelation (endpoint0 p) (endpoint1 p) (curvature p) := by
  sorry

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
  sorry

theorem network_common_inheritance (c : Clock) (r : Rates) {s q : ℝ}
    (hs : 0 < s) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ¬populationLogDet (crossTransform (coefficients c r s) q) <
      populationLogDet (sisterTransform (coefficients c r s) q 1) := by
  sorry

end LogDetAnomaliesChallenge
