import UnboundedEdges.Main

noncomputable section
open scoped BigOperators Topology
open MeasureTheory ProbabilityTheory Filter
namespace UnboundedEdgesChallenge
open UnboundedEdges
variable {S E A : Type*} [Fintype S] [DecidableEq S]

theorem edge_count (t : Tree E A) : t.edges + 1 = 2 * t.leaves := by
  exact UnboundedEdges.edge_count t

theorem matrix_unit (P : E → S → S → ℝ) (hP : Stochastic P)
    (y : A → S) (t : Tree E A) (s : S) :
    0 ≤ matrixPrune P y t s ∧ matrixPrune P y t s ≤ 1 := by
  exact UnboundedEdges.matrix_unit P hP y t s

theorem matrix_floor (P : E → S → S → ℝ) (hP : Stochastic P)
    {c : ℝ} (hc : 0 ≤ c) (y : A → S) (t : Tree E A) (hf : LeafFloor P c t) (s : S) :
    c ^ t.leaves ≤ matrixPrune P y t s := by
  exact UnboundedEdges.matrix_floor P hP hc y t hf s

theorem matrix_bounds (π : Stationary S) (P : E → S → S → ℝ) (hP : Stochastic P)
    {c : ℝ} (hc : 0 ≤ c) (y : A → S) (t : Tree E A) (hf : LeafFloor P c t) :
    c ^ t.leaves ≤ matrixProb π t P y ∧ matrixProb π t P y ≤ 1 := by
  exact UnboundedEdges.matrix_bounds π P hP hc y t hf

theorem matrix_lipschitz [Nonempty S] (π : Stationary S)
    (P Q : E → S → S → ℝ) (hP : Stochastic P) (hQ : Stochastic Q)
    {δ : ℝ} (hδ : 0 ≤ δ) (hPQ : ∀ e s v, |P e s v - Q e s v| ≤ δ)
    (y : A → S) (t : Tree E A) :
    |matrixProb π t P y - matrixProb π t Q y| ≤ Fintype.card S * t.edges * δ := by
  exact UnboundedEdges.matrix_lipschitz π P Q hP hQ hδ hPQ y t

theorem matrix_loss_bounds (π : Stationary S) (P : E → S → S → ℝ) (hP : Stochastic P)
    {c : ℝ} (hc : 0 < c) (y : A → S) (t : Tree E A) (hf : LeafFloor P c t) :
    0 ≤ matrixLoss π t P y ∧ matrixLoss π t P y ≤ -Real.log (c ^ t.leaves) := by
  exact UnboundedEdges.matrix_loss_bounds π P hP hc y t hf

theorem matrix_loss_lipschitz [Nonempty S] (π : Stationary S)
    (P Q : E → S → S → ℝ) (hP : Stochastic P) (hQ : Stochastic Q)
    {c δ : ℝ} (hc : 0 < c) (hδ : 0 ≤ δ)
    (hPQ : ∀ e s v, |P e s v - Q e s v| ≤ δ)
    (y : A → S) (t : Tree E A) (hfP : LeafFloor P c t) (hfQ : LeafFloor Q c t) :
    |matrixLoss π t P y - matrixLoss π t Q y| ≤ Fintype.card S * t.edges * δ / c ^ t.leaves := by
  exact UnboundedEdges.matrix_loss_lipschitz π P Q hP hQ hc hδ hPQ y t hfP hfQ

theorem semigroup_pendant_floor (P : ℝ → S → S → ℝ) {e t c : ℝ}
    (he : 0 ≤ e) (het : e ≤ t)
    (hP : ∀ a, 0 ≤ a → Stochastic (fun _ : Unit => P a))
    (hsemigroup : ∀ a b, 0 ≤ a → 0 ≤ b → ∀ s v, P (a + b) s v = ∑ w, P a s w * P b w v)
    (hfloor : ∀ s v, c ≤ P e s v) (s v : S) : c ≤ P t s v := by
  exact UnboundedEdges.semigroup_pendant_floor P he het hP hsemigroup hfloor s v

theorem grid_cover {E : Type*} {q : ℕ} (hq : 0 < q) {z : E → ℝ}
    (hz : Cube z) : ∃ v : E → Fin (q + 1),
    Cube (gridPoint q v) ∧ ∀ e, |z e - gridPoint q v e| ≤ 1 / (q : ℝ) := by
  exact UnboundedEdges.grid_cover hq hz

theorem finite_parameter_net {Θ T I : Type*} [Nonempty Θ]
    (topology : Θ → T) (encode : Θ → I → ℝ) (hbox : ∀ θ, Cube (encode θ))
    {q : ℕ} (hq : 0 < q) :
    ∃ net : T × (I → Fin (q + 1)) → Θ, ∀ θ, ∃ v,
      topology (net v) = topology θ ∧ ∀ i, |encode θ i - encode (net v) i| ≤ 2 / (q : ℝ) := by
  exact UnboundedEdges.finite_parameter_net topology encode hbox hq

theorem bounded_mean_tail {Ω B : Type*} [MeasurableSpace Ω]
    [Fintype B] [MeasurableSpace B]
    [MeasurableSingletonClass B] {N : ℕ} (hN : 0 < N)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Fin N → Ω → B)
    (hY : iIndepFun Y μ) (hmeas : ∀ i, Measurable (Y i)) (f : B → ℝ) {C ε : ℝ}
    (hC : 0 < C) (hε : 0 ≤ ε) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ C) :
    μ.real {ω | ε < |empirical Y f ω - population μ Y f|} ≤
      2 * Real.exp (-2 * N * ε ^ 2 / C ^ 2) := by
  exact UnboundedEdges.bounded_mean_tail hN μ Y hY hmeas f hC hε hf

theorem finite_net_tail {Θ I Ω B : Type*} [Fintype I] [MeasurableSpace Ω]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {N : ℕ} (hN : 0 < N) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Fin N → Ω → B) (hY : iIndepFun Y μ) (hmeas : ∀ i, Measurable (Y i))
    (score : Θ → B → ℝ) (net : I → Θ) {C b ε : ℝ}
    (hC : 0 < C) (hε : 0 ≤ ε) (hrange : ∀ θ y, 0 ≤ score θ y ∧ score θ y ≤ C)
    (hcover : ∀ θ, ∃ i, ∀ y, |score θ y - score (net i) y| ≤ b) :
    μ.real {ω | ∃ θ, ε + 2 * b < |empirical Y (score θ) ω - population μ Y (score θ)|} ≤
      2 * Fintype.card I * Real.exp (-2 * N * ε ^ 2 / C ^ 2) := by
  exact UnboundedEdges.finite_net_tail hN μ Y hY hmeas score net hC hε hrange hcover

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
  exact UnboundedEdges.markov_uniform_tail hN hn hq π trees topology kernels hc hP hfloor hleaves hnodes μ Y hY hmeas hε

theorem confidence_calibration {V C N δ : ℝ} (hV : 0 < V) (hC : 0 < C)
    (hN : 0 < N) (hδ : 0 < δ) (hδV : δ ≤ V) :
    V * Real.exp (-2 * N * (C * Real.sqrt (Real.log (V / δ) / (2 * N))) ^ 2 / C ^ 2) = δ := by
  exact UnboundedEdges.confidence_calibration hV hC hN hδ hδV

theorem mesh_bias {D s N a q : ℝ} (ha : 0 < a) (hq : 0 < q) (hN : 0 < N)
    (hmesh : 4 * D * s * N ≤ a * q) :
    4 * D * s / (a * q) ≤ 1 / N := by
  exact UnboundedEdges.mesh_bias ha hq hN hmesh

theorem minimizer_exists {Θ : Type*} [TopologicalSpace Θ]
    (L R : Θ → ℝ) (hL : Continuous L) (hR : Continuous R)
    (hL0 : ∀ θ, 0 ≤ L θ) (hcompact : ∀ b, IsCompact {θ | R θ ≤ b})
    (θ₀ : Θ) {regWeight : ℝ} (hWeight : 0 < regWeight) :
    ∃ θ, approximateMinimizer L R regWeight 0 θ := by
  exact UnboundedEdges.minimizer_exists L R hL hR hL0 hcompact θ₀ hWeight

theorem basic_inequality {Θ : Type*} (L Lhat R : Θ → ℝ) (truth fit : Θ)
    {regWeight ε η : ℝ} (hWeight : 0 ≤ regWeight) (hR : ∀ θ, 0 ≤ R θ)
    (herror : ∀ θ, |Lhat θ - L θ| ≤ ε)
    (hfit : approximateMinimizer Lhat R regWeight η fit) :
    L fit - L truth + regWeight * R fit ≤ 2 * ε + η + regWeight * R truth ∧
    L fit - L truth ≤ 2 * ε + η + regWeight * R truth := by
  exact UnboundedEdges.basic_inequality L Lhat R truth fit hWeight hR herror hfit

theorem penalty_localization {Θ : Type*} (L Lhat R : Θ → ℝ) (truth fit : Θ)
    {regWeight ε η : ℝ} (hWeight : 0 < regWeight) (hR : ∀ θ, 0 ≤ R θ)
    (htruth : ∀ θ, L truth ≤ L θ)
    (herror : ∀ θ, |Lhat θ - L θ| ≤ ε)
    (hfit : approximateMinimizer Lhat R regWeight η fit) :
    R fit ≤ R truth + (2 * ε + η) / regWeight := by
  exact UnboundedEdges.penalty_localization L Lhat R truth fit hWeight hR htruth herror hfit

theorem observed_localization {Θ : Type*} (Lhat R : Θ → ℝ) (guide fit : Θ)
    {regWeight η : ℝ} (hWeight : 0 < regWeight) (hL : ∀ θ, 0 ≤ Lhat θ)
    (hfit : approximateMinimizer Lhat R regWeight η fit) :
    R fit ≤ R guide + (Lhat guide + η) / regWeight := by
  exact UnboundedEdges.observed_localization Lhat R guide fit hWeight hL hfit

theorem observed_radius {Θ : Type*} [MetricSpace Θ] (Lhat : Θ → ℝ) (guide fit : Θ)
    {regWeight η : ℝ} (hWeight : 0 < regWeight) (hL : ∀ θ, 0 ≤ Lhat θ)
    (hfit : approximateMinimizer Lhat (fun θ => dist θ guide ^ 2) regWeight η fit) :
    dist fit guide ≤ Real.sqrt ((Lhat guide + η) / regWeight) := by
  exact UnboundedEdges.observed_radius Lhat guide fit hWeight hL hfit

theorem observed_coordinate_cap {Θ I : Type*}
    (Lhat radius : Θ → ℝ) (coordinate : I → Θ → ℝ) (centre : I → ℝ)
    (reference fit : Θ) {regWeight η : ℝ} (hWeight : 0 < regWeight) (hL : ∀ θ, 0 ≤ Lhat θ)
    (hcoordinate : ∀ i θ, |coordinate i θ - centre i| ≤ radius θ)
    (hfit : approximateMinimizer Lhat (fun θ => radius θ ^ 2) regWeight η fit) :
    ∀ i, coordinate i fit ≤ centre i +
      Real.sqrt (radius reference ^ 2 + (Lhat reference + η) / regWeight) := by
  exact UnboundedEdges.observed_coordinate_cap Lhat radius coordinate centre reference fit hWeight hL hcoordinate hfit

theorem squared_distance_compact {Θ : Type*} [MetricSpace Θ] [ProperSpace Θ]
    (guide : Θ) (b : ℝ) : IsCompact {θ | dist θ guide ^ 2 ≤ b} := by
  exact UnboundedEdges.squared_distance_compact guide b

theorem compact_separation {Θ : Type*} [MetricSpace Θ] (L R : Θ → ℝ)
    (hL : Continuous L) (hcompact : ∀ b, IsCompact {θ | R θ ≤ b}) (truth : Θ)
    (hmin : ∀ θ, L truth ≤ L θ) (hunique : ∀ θ, L θ = L truth → θ = truth)
    (b : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ gap, 0 < gap ∧ ∀ θ, R θ ≤ b → r ≤ dist θ truth → gap ≤ L θ - L truth := by
  exact UnboundedEdges.compact_separation L R hL hcompact truth hmin hunique b hr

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
  exact UnboundedEdges.regularized_consistency L R hL hR hcompact truth hmin hunique Lhat fit regWeight ε η hWeight hWeight0 hε0 hη0 herror hfit hschedule

theorem ae_uniform_from_tail {Θ Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (L : Θ → ℝ)
    (Lhat : ℕ → Ω → Θ → ℝ) (ε δ : ℕ → ℝ)
    (hδ : ∀ n, 0 ≤ δ n) (hsum : Summable δ)
    (htail : ∀ n, μ.real {ω | ∃ θ, ε n < |Lhat n ω θ - L θ|} ≤ δ n) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ θ, |Lhat n ω θ - L θ| ≤ ε n := by
  exact UnboundedEdges.ae_uniform_from_tail μ L Lhat ε δ hδ hsum htail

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
  exact UnboundedEdges.ae_regularized_consistency μ L R hL hR hcompact truth hmin hunique Lhat fit regWeight ε η δ hWeight hWeight0 hε0 hη0 hδ hsum htail hfit hschedule

theorem localized_rate {Θ : Type*} [MetricSpace Θ]
    (L Lhat R : Θ → ℝ) (truth fit : Θ) {regWeight ε η B A : ℝ} {m : ℕ}
    (hWeight : 0 < regWeight) (hR : ∀ θ, 0 ≤ R θ) (hmin : ∀ θ, L truth ≤ L θ)
    (herror : ∀ θ, |Lhat θ - L θ| ≤ ε)
    (hfit : approximateMinimizer Lhat R regWeight η fit)
    (hschedule : 2 * ε + η ≤ B * regWeight) (hA : 0 ≤ A)
    (hinverse : ∀ θ, R θ ≤ R truth + B → dist θ truth ^ m ≤ A * (L θ - L truth)) :
    dist fit truth ^ m ≤ A * (2 * ε + η + regWeight * R truth) := by
  exact UnboundedEdges.localized_rate L Lhat R truth fit hWeight hR hmin herror hfit hschedule hA hinverse

theorem refresh_kernel (π : Stationary S) (x : ℝ) (f : S → ℝ) (s : S) :
    refresh π x f s = ∑ v, (x * (if s = v then 1 else 0) + (1 - x) * π.prob v) * f v := by
  exact UnboundedEdges.refresh_kernel π x f s

theorem site_bounds (π : Stationary S) {u : ℝ} (hu : 0 ≤ u ∧ u ≤ 1)
    {z : E → ℝ} (hz : Cube z) (y : A → S) (t : Tree E A) :
    floorProb π u t.leaves ≤ siteProb π u t z y ∧ siteProb π u t z y ≤ 1 := by
  exact UnboundedEdges.site_bounds π hu hz y t

theorem site_lipschitz (π : Stationary S) {u : ℝ} (hu : 0 ≤ u ∧ u ≤ 1)
    {z w : E → ℝ} (hz : Cube z) (hw : Cube w) {δ : ℝ} (hδ : 0 ≤ δ)
    (hzw : ∀ e, |z e - w e| ≤ δ) (y : A → S) (t : Tree E A) :
    |siteProb π u t z y - siteProb π u t w y| ≤ t.edges * δ := by
  exact UnboundedEdges.site_lipschitz π hu hz hw hδ hzw y t

theorem loss_bounds (π : Stationary S) {u : ℝ} (hu : 0 ≤ u ∧ u < 1)
    {z : E → ℝ} (hz : Cube z) (y : A → S) (t : Tree E A) :
    0 ≤ loss π u t z y ∧ loss π u t z y ≤ -Real.log (floorProb π u t.leaves) := by
  exact UnboundedEdges.loss_bounds π hu hz y t

theorem loss_lipschitz (π : Stationary S) {u : ℝ} (hu : 0 ≤ u ∧ u < 1)
    {z w : E → ℝ} (hz : Cube z) (hw : Cube w) {δ : ℝ} (hδ : 0 ≤ δ)
    (hzw : ∀ e, |z e - w e| ≤ δ) (y : A → S) (t : Tree E A) :
    |loss π u t z y - loss π u t w y| ≤ t.edges * δ / floorProb π u t.leaves := by
  exact UnboundedEdges.loss_lipschitz π hu hz hw hδ hzw y t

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
  exact UnboundedEdges.uniform_tail hN hn hq π hu trees hnodes hleaves μ Y hY hmeas hε

end UnboundedEdgesChallenge
