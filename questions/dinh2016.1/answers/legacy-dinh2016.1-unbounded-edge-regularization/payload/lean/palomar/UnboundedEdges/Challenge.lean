import Mathlib

-- BEGIN SHARED DEFINITIONS
noncomputable section
open scoped BigOperators
open MeasureTheory ProbabilityTheory Filter

namespace UnboundedEdges

/-- A fixed, positive stationary law for an equal-input substitution model. -/
structure Stationary (S : Type*) [Fintype S] where
  prob : S → ℝ
  nonneg : ∀ s, 0 ≤ prob s
  total : ∑ s, prob s = 1
  lower : ℝ
  lower_pos : 0 < lower
  lower_le : ∀ s, lower ≤ prob s

def average {S : Type*} [Fintype S] (π : Stationary S) (f : S → ℝ) : ℝ :=
  ∑ s, π.prob s * f s

/-- Retain the parental state with probability x; otherwise redraw from π. -/
def refresh {S : Type*} [Fintype S] (π : Stationary S)
    (x : ℝ) (f : S → ℝ) (s : S) : ℝ :=
  x * f s + (1 - x) * average π f

/-- A rooted binary pruning expression. Every node carries its incoming edge.
The incoming edge at the root is harmless under the stationary root average. -/
inductive Tree (E A : Type*)
  | leaf (edge : E) (taxon : A)
  | fork (edge : E) (left right : Tree E A)

def Tree.leaves {E A : Type*} : Tree E A → ℕ
  | .leaf _ _ => 1
  | .fork _ l r => l.leaves + r.leaves

def Tree.edges {E A : Type*} : Tree E A → ℕ
  | .leaf _ _ => 1
  | .fork _ l r => 1 + l.edges + r.edges

def Cube {E : Type*} (z : E → ℝ) : Prop := ∀ e, 0 ≤ z e ∧ z e ≤ 1

/-- Pendant fidelity is u*z; interior fidelity is z. Thus z ranges over one
fixed cube, and z=0 includes the limit of an infinitely long edge. -/
def prune {S E A : Type*} [Fintype S] [DecidableEq S]
    (π : Stationary S) (u : ℝ) (z : E → ℝ) (y : A → S) : Tree E A → S → ℝ
  | .leaf e a => refresh π (u * z e) (fun s => if s = y a then 1 else 0)
  | .fork e l r => refresh π (z e) (fun s => prune π u z y l s * prune π u z y r s)

def siteProb {S E A : Type*} [Fintype S] [DecidableEq S]
    (π : Stationary S) (u : ℝ) (t : Tree E A) (z : E → ℝ) (y : A → S) : ℝ :=
  average π (prune π u z y t)

def floorProb {S : Type*} [Fintype S] (π : Stationary S) (u : ℝ) (n : ℕ) : ℝ :=
  ((1 - u) * π.lower) ^ n

def loss {S E A : Type*} [Fintype S] [DecidableEq S]
    (π : Stationary S) (u : ℝ) (t : Tree E A) (z : E → ℝ) (y : A → S) : ℝ :=
  -Real.log (siteProb π u t z y)

def Stochastic {S E : Type*} [Fintype S] (P : E → S → S → ℝ) : Prop :=
  (∀ e s v, 0 ≤ P e s v) ∧ ∀ e s, ∑ v, P e s v = 1

def LeafFloor {S E A : Type*} (P : E → S → S → ℝ) (c : ℝ) : Tree E A → Prop
  | .leaf e _ => ∀ s v, c ≤ P e s v
  | .fork _ l r => LeafFloor P c l ∧ LeafFloor P c r

/-- Ordinary Markov pruning for arbitrary edge transition matrices. -/
def matrixPrune {S E A : Type*} [Fintype S]
    (P : E → S → S → ℝ) (y : A → S) : Tree E A → S → ℝ
  | .leaf e a => fun s => P e s (y a)
  | .fork e l r => fun s => ∑ v, P e s v * (matrixPrune P y l v * matrixPrune P y r v)

def matrixProb {S E A : Type*} [Fintype S] (π : Stationary S)
    (t : Tree E A) (P : E → S → S → ℝ) (y : A → S) : ℝ :=
  average π (matrixPrune P y t)

def matrixLoss {S E A : Type*} [Fintype S] (π : Stationary S)
    (t : Tree E A) (P : E → S → S → ℝ) (y : A → S) : ℝ :=
  -Real.log (matrixProb π t P y)

def gridPoint {E : Type*} (q : ℕ) (v : E → Fin (q + 1)) : E → ℝ :=
  fun e => (v e : ℕ) / (q : ℝ)

def empirical {Ω B : Type*} {N : ℕ} (Y : Fin N → Ω → B)
    (f : B → ℝ) (ω : Ω) : ℝ := (∑ i, f (Y i ω)) / (N : ℝ)

def population {Ω B : Type*} [MeasurableSpace Ω] {N : ℕ}
    (μ : Measure Ω) (Y : Fin N → Ω → B) (f : B → ℝ) : ℝ :=
  (∑ i, ∫ ω, f (Y i ω) ∂μ) / (N : ℝ)

/-- The uniform event includes every topology and every finite or infinite edge. -/
def badEvent {S E A T Ω : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace Ω] {N : ℕ} (π : Stationary S) (u : ℝ)
    (trees : T → Tree E A) (μ : Measure Ω) (Y : Fin N → Ω → (A → S))
    (b : ℝ) : Set Ω :=
  {ω | ∃ τ z, Cube z ∧
    b < |empirical Y (loss π u (trees τ) z) ω -
      population μ Y (loss π u (trees τ) z)|}

def approximateMinimizer {Θ : Type*} (L R : Θ → ℝ)
    (regWeight η : ℝ) (θ : Θ) : Prop :=
  ∀ x, L θ + regWeight * R θ ≤ L x + regWeight * R x + η

end UnboundedEdges
-- END SHARED DEFINITIONS

noncomputable section
open scoped BigOperators Topology
open MeasureTheory ProbabilityTheory Filter
namespace UnboundedEdgesChallenge
open UnboundedEdges
variable {S E A : Type*} [Fintype S] [DecidableEq S]

theorem edge_count (t : Tree E A) : t.edges + 1 = 2 * t.leaves := by
  sorry

theorem matrix_unit (P : E → S → S → ℝ) (hP : Stochastic P)
    (y : A → S) (t : Tree E A) (s : S) :
    0 ≤ matrixPrune P y t s ∧ matrixPrune P y t s ≤ 1 := by
  sorry

theorem matrix_floor (P : E → S → S → ℝ) (hP : Stochastic P)
    {c : ℝ} (hc : 0 ≤ c) (y : A → S) (t : Tree E A) (hf : LeafFloor P c t) (s : S) :
    c ^ t.leaves ≤ matrixPrune P y t s := by
  sorry

theorem matrix_bounds (π : Stationary S) (P : E → S → S → ℝ) (hP : Stochastic P)
    {c : ℝ} (hc : 0 ≤ c) (y : A → S) (t : Tree E A) (hf : LeafFloor P c t) :
    c ^ t.leaves ≤ matrixProb π t P y ∧ matrixProb π t P y ≤ 1 := by
  sorry

theorem matrix_lipschitz [Nonempty S] (π : Stationary S)
    (P Q : E → S → S → ℝ) (hP : Stochastic P) (hQ : Stochastic Q)
    {δ : ℝ} (hδ : 0 ≤ δ) (hPQ : ∀ e s v, |P e s v - Q e s v| ≤ δ)
    (y : A → S) (t : Tree E A) :
    |matrixProb π t P y - matrixProb π t Q y| ≤ Fintype.card S * t.edges * δ := by
  sorry

theorem matrix_loss_bounds (π : Stationary S) (P : E → S → S → ℝ) (hP : Stochastic P)
    {c : ℝ} (hc : 0 < c) (y : A → S) (t : Tree E A) (hf : LeafFloor P c t) :
    0 ≤ matrixLoss π t P y ∧ matrixLoss π t P y ≤ -Real.log (c ^ t.leaves) := by
  sorry

theorem matrix_loss_lipschitz [Nonempty S] (π : Stationary S)
    (P Q : E → S → S → ℝ) (hP : Stochastic P) (hQ : Stochastic Q)
    {c δ : ℝ} (hc : 0 < c) (hδ : 0 ≤ δ)
    (hPQ : ∀ e s v, |P e s v - Q e s v| ≤ δ)
    (y : A → S) (t : Tree E A) (hfP : LeafFloor P c t) (hfQ : LeafFloor Q c t) :
    |matrixLoss π t P y - matrixLoss π t Q y| ≤ Fintype.card S * t.edges * δ / c ^ t.leaves := by
  sorry

theorem semigroup_pendant_floor (P : ℝ → S → S → ℝ) {e t c : ℝ}
    (he : 0 ≤ e) (het : e ≤ t)
    (hP : ∀ a, 0 ≤ a → Stochastic (fun _ : Unit => P a))
    (hsemigroup : ∀ a b, 0 ≤ a → 0 ≤ b → ∀ s v, P (a + b) s v = ∑ w, P a s w * P b w v)
    (hfloor : ∀ s v, c ≤ P e s v) (s v : S) : c ≤ P t s v := by
  sorry

theorem grid_cover {E : Type*} {q : ℕ} (hq : 0 < q) {z : E → ℝ}
    (hz : Cube z) : ∃ v : E → Fin (q + 1),
    Cube (gridPoint q v) ∧ ∀ e, |z e - gridPoint q v e| ≤ 1 / (q : ℝ) := by
  sorry

theorem finite_parameter_net {Θ T I : Type*} [Nonempty Θ]
    (topology : Θ → T) (encode : Θ → I → ℝ) (hbox : ∀ θ, Cube (encode θ))
    {q : ℕ} (hq : 0 < q) :
    ∃ net : T × (I → Fin (q + 1)) → Θ, ∀ θ, ∃ v,
      topology (net v) = topology θ ∧ ∀ i, |encode θ i - encode (net v) i| ≤ 2 / (q : ℝ) := by
  sorry

theorem bounded_mean_tail {Ω B : Type*} [MeasurableSpace Ω]
    [Fintype B] [MeasurableSpace B]
    [MeasurableSingletonClass B] {N : ℕ} (hN : 0 < N)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Fin N → Ω → B)
    (hY : iIndepFun Y μ) (hmeas : ∀ i, Measurable (Y i)) (f : B → ℝ) {C ε : ℝ}
    (hC : 0 < C) (hε : 0 ≤ ε) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ C) :
    μ.real {ω | ε < |empirical Y f ω - population μ Y f|} ≤
      2 * Real.exp (-2 * N * ε ^ 2 / C ^ 2) := by
  sorry

theorem finite_net_tail {Θ I Ω B : Type*} [Fintype I] [MeasurableSpace Ω]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {N : ℕ} (hN : 0 < N) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Fin N → Ω → B) (hY : iIndepFun Y μ) (hmeas : ∀ i, Measurable (Y i))
    (score : Θ → B → ℝ) (net : I → Θ) {C b ε : ℝ}
    (hC : 0 < C) (hε : 0 ≤ ε) (hrange : ∀ θ y, 0 ≤ score θ y ∧ score θ y ≤ C)
    (hcover : ∀ θ, ∃ i, ∀ y, |score θ y - score (net i) y| ≤ b) :
    μ.real {ω | ∃ θ, ε + 2 * b < |empirical Y (score θ) ω - population μ Y (score θ)|} ≤
      2 * Fintype.card I * Real.exp (-2 * N * ε ^ 2 / C ^ 2) := by
  sorry

theorem markov_uniform_tail {Θ T Ω : Type*} [Nonempty Θ] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [Fintype E] [Fintype A] [Fintype T] [MeasurableSpace Ω]
    {N n D q : ℕ} (hN : 0 < N) (hn : 0 < n) (hq : 0 < q)
    (π : Stationary S) (trees : T → Tree E A) (topology : Θ → T)
    (kernels : Θ → E → S → S → ℝ) {c : ℝ} (hc : 0 < c ∧ c < 1)
    (hP : ∀ θ, Stochastic (kernels θ))
    (hfloor : ∀ θ, LeafFloor (kernels θ) c (trees (topology θ)))
    (hleaves : ∀ τ, (trees τ).leaves = n) (hnodes : ∀ τ, (trees τ).edges ≤ D)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Fin N → Ω → (A → S)) (hY : iIndepFun Y μ) (hmeas : ∀ i, Measurable (Y i))
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ∃ θ, ε + 4 * D * Fintype.card S / (c ^ n * q) <
      |empirical Y (matrixLoss π (trees (topology θ)) (kernels θ)) ω -
        population μ Y (matrixLoss π (trees (topology θ)) (kernels θ))|} ≤
      2 * Fintype.card T * (q + 1 : ℝ) ^ (Fintype.card E * Fintype.card S ^ 2) *
        Real.exp (-2 * N * ε ^ 2 / (-Real.log (c ^ n)) ^ 2) := by
  sorry

theorem confidence_calibration {V C N δ : ℝ} (hV : 0 < V) (hC : 0 < C)
    (hN : 0 < N) (hδ : 0 < δ) (hδV : δ ≤ V) :
    V * Real.exp (-2 * N * (C * Real.sqrt (Real.log (V / δ) / (2 * N))) ^ 2 / C ^ 2) = δ := by
  sorry

theorem mesh_bias {D s N a q : ℝ} (ha : 0 < a) (hq : 0 < q) (hN : 0 < N)
    (hmesh : 4 * D * s * N ≤ a * q) :
    4 * D * s / (a * q) ≤ 1 / N := by
  sorry

theorem minimizer_exists {Θ : Type*} [TopologicalSpace Θ]
    (L R : Θ → ℝ) (hL : Continuous L) (hR : Continuous R)
    (hL0 : ∀ θ, 0 ≤ L θ) (hcompact : ∀ b, IsCompact {θ | R θ ≤ b})
    (θ₀ : Θ) {regWeight : ℝ} (hWeight : 0 < regWeight) :
    ∃ θ, approximateMinimizer L R regWeight 0 θ := by
  sorry

theorem basic_inequality {Θ : Type*} (L Lhat R : Θ → ℝ) (truth fit : Θ)
    {regWeight ε η : ℝ} (hWeight : 0 ≤ regWeight) (hR : ∀ θ, 0 ≤ R θ)
    (herror : ∀ θ, |Lhat θ - L θ| ≤ ε)
    (hfit : approximateMinimizer Lhat R regWeight η fit) :
    L fit - L truth + regWeight * R fit ≤ 2 * ε + η + regWeight * R truth ∧
    L fit - L truth ≤ 2 * ε + η + regWeight * R truth := by
  sorry

theorem penalty_localization {Θ : Type*} (L Lhat R : Θ → ℝ) (truth fit : Θ)
    {regWeight ε η : ℝ} (hWeight : 0 < regWeight) (hR : ∀ θ, 0 ≤ R θ)
    (htruth : ∀ θ, L truth ≤ L θ)
    (herror : ∀ θ, |Lhat θ - L θ| ≤ ε)
    (hfit : approximateMinimizer Lhat R regWeight η fit) :
    R fit ≤ R truth + (2 * ε + η) / regWeight := by
  sorry

theorem observed_localization {Θ : Type*} (Lhat R : Θ → ℝ) (guide fit : Θ)
    {regWeight η : ℝ} (hWeight : 0 < regWeight) (hL : ∀ θ, 0 ≤ Lhat θ)
    (hfit : approximateMinimizer Lhat R regWeight η fit) :
    R fit ≤ R guide + (Lhat guide + η) / regWeight := by
  sorry

theorem observed_radius {Θ : Type*} [MetricSpace Θ] (Lhat : Θ → ℝ) (guide fit : Θ)
    {regWeight η : ℝ} (hWeight : 0 < regWeight) (hL : ∀ θ, 0 ≤ Lhat θ)
    (hfit : approximateMinimizer Lhat (fun θ => dist θ guide ^ 2) regWeight η fit) :
    dist fit guide ≤ Real.sqrt ((Lhat guide + η) / regWeight) := by
  sorry

theorem observed_coordinate_cap {Θ I : Type*}
    (Lhat radius : Θ → ℝ) (coordinate : I → Θ → ℝ) (centre : I → ℝ)
    (reference fit : Θ) {regWeight η : ℝ} (hWeight : 0 < regWeight) (hL : ∀ θ, 0 ≤ Lhat θ)
    (hcoordinate : ∀ i θ, |coordinate i θ - centre i| ≤ radius θ)
    (hfit : approximateMinimizer Lhat (fun θ => radius θ ^ 2) regWeight η fit) :
    ∀ i, coordinate i fit ≤ centre i +
      Real.sqrt (radius reference ^ 2 + (Lhat reference + η) / regWeight) := by
  sorry

theorem squared_distance_compact {Θ : Type*} [MetricSpace Θ] [ProperSpace Θ]
    (guide : Θ) (b : ℝ) : IsCompact {θ | dist θ guide ^ 2 ≤ b} := by
  sorry

theorem compact_separation {Θ : Type*} [MetricSpace Θ] (L R : Θ → ℝ)
    (hL : Continuous L) (hcompact : ∀ b, IsCompact {θ | R θ ≤ b}) (truth : Θ)
    (hmin : ∀ θ, L truth ≤ L θ) (hunique : ∀ θ, L θ = L truth → θ = truth)
    (b : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ gap, 0 < gap ∧ ∀ θ, R θ ≤ b → r ≤ dist θ truth → gap ≤ L θ - L truth := by
  sorry

theorem regularized_consistency {Θ : Type*} [MetricSpace Θ]
    (L R : Θ → ℝ) (hL : Continuous L) (hR : ∀ θ, 0 ≤ R θ)
    (hcompact : ∀ b, IsCompact {θ | R θ ≤ b}) (truth : Θ)
    (hmin : ∀ θ, L truth ≤ L θ) (hunique : ∀ θ, L θ = L truth → θ = truth)
    (Lhat : ℕ → Θ → ℝ) (fit : ℕ → Θ) (regWeight ε η : ℕ → ℝ)
    (hWeight : ∀ n, 0 < regWeight n)
    (hWeight0 : Tendsto regWeight atTop (𝓝 0)) (hε0 : Tendsto ε atTop (𝓝 0))
    (hη0 : Tendsto η atTop (𝓝 0))
    (herror : ∀ᶠ n in atTop, ∀ θ, |Lhat n θ - L θ| ≤ ε n)
    (hfit : ∀ᶠ n in atTop, approximateMinimizer (Lhat n) R (regWeight n) (η n) (fit n))
    {B : ℝ} (hschedule : ∀ᶠ n in atTop, 2 * ε n + η n ≤ B * regWeight n) :
    Tendsto fit atTop (𝓝 truth) := by
  sorry

theorem ae_uniform_from_tail {Θ Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (L : Θ → ℝ)
    (Lhat : ℕ → Ω → Θ → ℝ) (ε δ : ℕ → ℝ)
    (hδ : ∀ n, 0 ≤ δ n) (hsum : Summable δ)
    (htail : ∀ n, μ.real {ω | ∃ θ, ε n < |Lhat n ω θ - L θ|} ≤ δ n) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ θ, |Lhat n ω θ - L θ| ≤ ε n := by
  sorry

theorem ae_regularized_consistency {Θ Ω : Type*} [MetricSpace Θ] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (L R : Θ → ℝ) (hL : Continuous L) (hR : ∀ θ, 0 ≤ R θ)
    (hcompact : ∀ b, IsCompact {θ | R θ ≤ b}) (truth : Θ)
    (hmin : ∀ θ, L truth ≤ L θ) (hunique : ∀ θ, L θ = L truth → θ = truth)
    (Lhat : ℕ → Ω → Θ → ℝ) (fit : ℕ → Ω → Θ) (regWeight ε η δ : ℕ → ℝ)
    (hWeight : ∀ n, 0 < regWeight n)
    (hWeight0 : Tendsto regWeight atTop (𝓝 0)) (hε0 : Tendsto ε atTop (𝓝 0))
    (hη0 : Tendsto η atTop (𝓝 0)) (hδ : ∀ n, 0 ≤ δ n) (hsum : Summable δ)
    (htail : ∀ n, μ.real {ω | ∃ θ, ε n < |Lhat n ω θ - L θ|} ≤ δ n)
    (hfit : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      approximateMinimizer (Lhat n ω) R (regWeight n) (η n) (fit n ω))
    {B : ℝ} (hschedule : ∀ᶠ n in atTop, 2 * ε n + η n ≤ B * regWeight n) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => fit n ω) atTop (𝓝 truth) := by
  sorry

theorem localized_rate {Θ : Type*} [MetricSpace Θ]
    (L Lhat R : Θ → ℝ) (truth fit : Θ) {regWeight ε η B A : ℝ} {m : ℕ}
    (hWeight : 0 < regWeight) (hR : ∀ θ, 0 ≤ R θ) (hmin : ∀ θ, L truth ≤ L θ)
    (herror : ∀ θ, |Lhat θ - L θ| ≤ ε)
    (hfit : approximateMinimizer Lhat R regWeight η fit)
    (hschedule : 2 * ε + η ≤ B * regWeight) (hA : 0 ≤ A)
    (hinverse : ∀ θ, R θ ≤ R truth + B → dist θ truth ^ m ≤ A * (L θ - L truth)) :
    dist fit truth ^ m ≤ A * (2 * ε + η + regWeight * R truth) := by
  sorry

theorem refresh_kernel (π : Stationary S) (x : ℝ) (f : S → ℝ) (s : S) :
    refresh π x f s = ∑ v, (x * (if s = v then 1 else 0) + (1 - x) * π.prob v) * f v := by
  sorry

theorem site_bounds (π : Stationary S) {u : ℝ} (hu : 0 ≤ u ∧ u ≤ 1)
    {z : E → ℝ} (hz : Cube z) (y : A → S) (t : Tree E A) :
    floorProb π u t.leaves ≤ siteProb π u t z y ∧ siteProb π u t z y ≤ 1 := by
  sorry

theorem site_lipschitz (π : Stationary S) {u : ℝ} (hu : 0 ≤ u ∧ u ≤ 1)
    {z w : E → ℝ} (hz : Cube z) (hw : Cube w) {δ : ℝ} (hδ : 0 ≤ δ)
    (hzw : ∀ e, |z e - w e| ≤ δ) (y : A → S) (t : Tree E A) :
    |siteProb π u t z y - siteProb π u t w y| ≤ t.edges * δ := by
  sorry

theorem loss_bounds (π : Stationary S) {u : ℝ} (hu : 0 ≤ u ∧ u < 1)
    {z : E → ℝ} (hz : Cube z) (y : A → S) (t : Tree E A) :
    0 ≤ loss π u t z y ∧ loss π u t z y ≤ -Real.log (floorProb π u t.leaves) := by
  sorry

theorem loss_lipschitz (π : Stationary S) {u : ℝ} (hu : 0 ≤ u ∧ u < 1)
    {z w : E → ℝ} (hz : Cube z) (hw : Cube w) {δ : ℝ} (hδ : 0 ≤ δ)
    (hzw : ∀ e, |z e - w e| ≤ δ) (y : A → S) (t : Tree E A) :
    |loss π u t z y - loss π u t w y| ≤ t.edges * δ / floorProb π u t.leaves := by
  sorry

theorem uniform_tail {S E A T Ω : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [Fintype E] [Fintype A] [Fintype T]
    [MeasurableSpace Ω]
    {N n D q : ℕ} (hN : 0 < N) (hn : 0 < n) (hq : 0 < q)
    (π : Stationary S) {u : ℝ} (hu : 0 < u ∧ u < 1)
    (trees : T → Tree E A) (hnodes : ∀ τ, (trees τ).edges ≤ D)
    (hleaves : ∀ τ, (trees τ).leaves = n)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Fin N → Ω → (A → S))
    (hY : iIndepFun Y μ) (hmeas : ∀ i, Measurable (Y i))
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real (badEvent π u trees μ Y (ε + 2 * D / (floorProb π u n * q))) ≤
      2 * Fintype.card T * (q + 1 : ℝ) ^ Fintype.card E *
        Real.exp (-2 * N * ε ^ 2 / (-Real.log (floorProb π u n)) ^ 2) := by
  sorry

end UnboundedEdgesChallenge
