module

public import LogDetBound.DistanceDefs
public import LogDetBound.BasisDefs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
namespace LogDetBoundChallenge
open LogDetBound Matrix Filter
open MeasureTheory hiding average
open scoped BigOperators Topology Matrix.Norms.Operator

theorem exp_series {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Mat ι) :
    HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • M ^ n) (NormedSpace.exp M) := by
  sorry

theorem exp_null_vector {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Mat ι) (x : ι → ℝ) (hx : M *ᵥ x = 0) :
    NormedSpace.exp M *ᵥ x = x := by
  sorry

theorem powers_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Mat ι) (h : ∀ i j, 0 ≤ M i j) (n : ℕ) (i j : ι) :
    0 ≤ (M ^ n) i j := by
  sorry

theorem exp_entry_pos {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Mat ι) (h : ∀ i j, 0 < M i j) (i j : ι) :
    0 < NormedSpace.exp M i j := by
  sorry

theorem exp_shift {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Mat ι) (s : ℝ) :
    NormedSpace.exp (M + s • (1 : Mat ι)) = Real.exp s • NormedSpace.exp M := by
  sorry

theorem positive_stationary {ι : Type*} [Fintype ι] (π : ι → ℝ) (Q : Mat ι) (hn : ∀ i, 0 ≤ π i)
    (ht : ∑ i, π i = 1) (hoff : ∀ i j, i ≠ j → 0 < Q i j)
    (he : π ᵥ* Q = 0) (j : ι) : 0 < π j := by
  sorry

theorem transition_positive {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Rate ι) (t : ℝ) (ht : 0 < t) (i j : ι) :
    0 < transition R t i j := by
  sorry

theorem transition_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Rate ι) : transition R 0 = 1 := by
  sorry

theorem transition_kernel {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Rate ι) (t : ℝ) (ht : 0 ≤ t) :
    StationaryKernel R.π (transition R t) := by
  sorry

theorem transition_compose {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Rate ι) (s t : ℝ) :
    transition R (s + t) = transition R s * transition R t := by
  sorry

theorem transition_unit {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Rate ι) (t : ℝ) : IsUnit (transition R t) := by
  sorry

theorem row_variance {ι : Type*} [Fintype ι] (p x : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i = 1) :
    (∑ i, p i * x i) ^ 2 ≤ ∑ i, p i * (x i ^ 2) := by
  sorry

theorem kernel_contraction {ι : Type*} [Fintype ι] (π x : ι → ℝ) (P : Mat ι)
    (hp : ∀ i, 0 < π i) (h : StationaryKernel π P) :
    weightedSquare π (P *ᵥ x) ≤ weightedSquare π x := by
  sorry

theorem diagonal_square {ι : Type*} [Fintype ι] [DecidableEq ι] (π x : ι → ℝ) :
    bilinear (diagonal π) x x = weightedSquare π x := by
  sorry

theorem pair_bilinear {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Rate ι) (t : ℝ) (x y : ι → ℝ) :
    bilinear (pairSite R t) x y =
      bilinear (diagonal R.π) (transition R t *ᵥ x) (transition R t *ᵥ y) := by
  sorry

theorem pair_square {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Rate ι) (t : ℝ) (x : ι → ℝ) :
    bilinear (pairSite R t) x x = weightedSquare R.π (transition R t *ᵥ x) := by
  sorry

theorem pair_monotone {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Rate ι) (s t : ℝ) (hst : s ≤ t) (x : ι → ℝ) :
    bilinear (pairSite R t) x x ≤ bilinear (pairSite R s) x x := by
  sorry

theorem pair_marginal_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Rate ι) (t : ℝ) (ht : 0 ≤ t) (x : ι → ℝ) :
    bilinear (pairSite R t) x x ≤ bilinear (diagonal R.π) x x := by
  sorry

theorem pair_strict {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Rate ι) (t : ℝ) (x : ι → ℝ) (hx : x ≠ 0) :
    0 < bilinear (pairSite R t) x x := by
  sorry

theorem pair_symmetric {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Rate ι) (t : ℝ) : (pairSite R t)ᵀ = pairSite R t := by
  sorry

theorem pair_positive {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Rate ι) (t : ℝ) (ht : 0 < t) (i j : ι) :
    0 < pairSite R t i j := by
  sorry

theorem pair_row {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Rate ι) (t : ℝ) (ht : 0 ≤ t) (i : ι) :
    ∑ j, pairSite R t i j = R.π i := by
  sorry

theorem pair_separation {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] (R : Rate ι) (s t : ℝ) (h : s < t) :
    pairSite R t ≠ pairSite R s := by
  sorry

theorem pair_comparison {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Rate ι) (s t : ℝ) (h : s ≤ t) :
    (pairSite R s - pairSite R t).PosSemidef := by
  sorry

theorem selection_bound (γ : ℝ) (h : 0 ≤ γ) (h' : γ ≤ 1)
    (f g : Bool → ℝ) (hle : ∀ i, f i ≤ g i) :
    (∑ i, choice γ i * f i) ≤ ∑ i, choice γ i * g i := by
  sorry

theorem selection_positive (γ : ℝ) (h : 0 ≤ γ) (h' : γ ≤ 1)
    (f : Bool → ℝ) (hf : ∀ i, 0 < f i) :
    0 < ∑ i, choice γ i * f i := by
  sorry

theorem selection_constant (γ a : ℝ) : (∑ i, choice γ i * a) = a := by
  sorry

theorem outgroup_time_pos {ι : Type*} [Fintype ι] (d : Draw ι) (i : Bool) : 0 < outgroupTime d i := by
  sorry

theorem sister_time_pos {ι : Type*} [Fintype ι] (d : Draw ι) (i j : Bool) : 0 < sisterTime d i j := by
  sorry

theorem sister_expansion {ι : Type*} [Fintype ι] [DecidableEq ι] (d : Draw ι) (x y : ι → ℝ) :
    bilinear (sisterSite d) x y =
      ∑ i, choice d.γ i * ∑ j, choice d.γ j *
        bilinear (pairSite d.rate (sisterTime d i j)) x y := by
  sorry

theorem cross_expansion {ι : Type*} [Fintype ι] [DecidableEq ι] (d : Draw ι) (x y : ι → ℝ) :
    bilinear (crossSite d) x y =
      ∑ i, choice d.γ i * bilinear (pairSite d.rate (outgroupTime d i)) x y := by
  sorry

theorem conditional_symmetry {ι : Type*} [Fintype ι] [DecidableEq ι] (d : Draw ι) :
    (sisterSite d)ᵀ = sisterSite d ∧ (crossSite d)ᵀ = crossSite d := by
  sorry

theorem sister_entry_pos {ι : Type*} [Fintype ι] [DecidableEq ι] (d : Draw ι) (k l : ι) : 0 < sisterSite d k l := by
  sorry

theorem sister_ceiling {ι : Type*} [Fintype ι] [DecidableEq ι] (d : Draw ι) (x : ι → ℝ) :
    bilinear (sisterSite d) x x ≤ bilinear (diagonal d.rate.π) x x := by
  sorry

theorem cross_strict {ι : Type*} [Fintype ι] [DecidableEq ι] (d : Draw ι) (x : ι → ℝ) (hx : x ≠ 0) :
    0 < bilinear (crossSite d) x x := by
  sorry

theorem conditional_rows {ι : Type*} [Fintype ι] [DecidableEq ι] (d : Draw ι) (k : ι) :
    ∑ l, sisterSite d k l = d.rate.π k ∧ ∑ l, crossSite d k l = d.rate.π k := by
  sorry

theorem cross_entry_pos {ι : Type*} [Fintype ι] [DecidableEq ι] (d : Draw ι) (k l : ι) : 0 < crossSite d k l := by
  sorry

theorem sister_floor {ι : Type*} [Fintype ι] [DecidableEq ι] (d : Draw ι) (x : ι → ℝ) :
    bilinear (pairSite d.rate d.tail) x x + d.γ ^ 2 *
      (bilinear (pairSite d.rate (outgroupTime d true)) x x -
        bilinear (pairSite d.rate d.tail) x x) ≤ bilinear (sisterSite d) x x := by
  sorry

theorem cross_formula {ι : Type*} [Fintype ι] [DecidableEq ι] (d : Draw ι) (x y : ι → ℝ) :
    bilinear (crossSite d) x y = bilinear (pairSite d.rate d.tail) x y + d.γ *
      (bilinear (pairSite d.rate (outgroupTime d true)) x y -
        bilinear (pairSite d.rate d.tail) x y) := by
  sorry

theorem quadratic_expand {ι : Type*} [Fintype ι] (A : Mat ι) (hA : Aᵀ = A) (x y : ι → ℝ) (a : ℝ) :
    bilinear A (a • x + y) (a • x + y) =
      a ^ 2 * bilinear A x x + 2 * a * bilinear A x y + bilinear A y y := by
  sorry

theorem conditional_floor {ι : Type*} [Fintype ι] [DecidableEq ι] (d : Draw ι) (x y : ι → ℝ) :
    bilinear (pairSite d.rate d.tail) (x + y) (x + y) ≤
      blockForm (sisterSite d) (crossSite d) (diagonal d.rate.π) x y := by
  sorry

theorem conditional_block_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (d : Draw ι) (x y : ι → ℝ) :
    0 ≤ blockForm (sisterSite d) (crossSite d) (diagonal d.rate.π) x y := by
  sorry

theorem conditional_block_strict {ι : Type*} [Fintype ι] [DecidableEq ι] (d : Draw ι) (x y : ι → ℝ) (h : x + y ≠ 0) :
    0 < blockForm (sisterSite d) (crossSite d) (diagonal d.rate.π) x y := by
  sorry

theorem symmetric_positive {ι : Type*} [Fintype ι] (A : Mat ι) (ha : Aᵀ = A)
    (h : ∀ x, x ≠ 0 → 0 < bilinear A x x) : A.PosDef := by
  sorry

theorem average_strict {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (g : Ω → ℝ)
    (hi : Integrable g μ) (hp : ∀ ω, 0 < g ω) : 0 < ∫ ω, g ω ∂μ := by
  sorry

theorem average_bilinear {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (F : Ω → Mat ι)
    (h : ∀ i j, Integrable (fun ω => F ω i j) μ) (x y : ι → ℝ) :
    Integrable (fun ω => bilinear (F ω) x y) μ ∧
    bilinear (average μ F) x y = ∫ ω, bilinear (F ω) x y ∂μ := by
  sorry

theorem average_marginal {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → Draw ι) (h : SiteIntegrable μ f) :
    (∀ i j, Integrable (fun ω => diagonal (f ω).rate.π i j) μ) ∧
    average μ (fun ω => diagonal (f ω).rate.π) = diagonal (marginal μ f) := by
  sorry

theorem positive_marginal {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → Draw ι)
    (h : SiteIntegrable μ f) (i : ι) : 0 < marginal μ f i := by
  sorry

theorem average_block {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → Draw ι) (h : SiteIntegrable μ f)
    (x y : ι → ℝ) :
    Integrable (fun ω =>
      blockForm (sisterSite (f ω)) (crossSite (f ω)) (diagonal (f ω).rate.π) x y) μ ∧
    blockForm (sisters μ f) (outgroup μ f) (diagonal (marginal μ f)) x y =
      ∫ ω, blockForm (sisterSite (f ω)) (crossSite (f ω)) (diagonal (f ω).rate.π) x y ∂μ := by
  sorry

theorem average_symmetry {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → Draw ι) :
    (sisters μ f)ᵀ = sisters μ f ∧ (outgroup μ f)ᵀ = outgroup μ f := by
  sorry

theorem average_trace {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (F : Ω → Mat ι)
    (h : ∀ i j, Integrable (fun ω => F ω i j) μ) :
    Integrable (fun ω => (F ω).trace) μ ∧
      (average μ F).trace = ∫ ω, (F ω).trace ∂μ := by
  sorry

theorem average_pair_positive {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (R : Ω → Rate ι) (s : Ω → ℝ) (h : ∀ i j, Integrable (fun ω => pairSite (R ω) (s ω) i j) μ) :
    (average μ (fun ω => pairSite (R ω) (s ω))).PosDef := by
  sorry

theorem average_pair_order {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω] [Nontrivial ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (R : Ω → Rate ι) (s t : Ω → ℝ)
    (hs : ∀ i j, Integrable (fun ω => pairSite (R ω) (s ω) i j) μ)
    (ht : ∀ i j, Integrable (fun ω => pairSite (R ω) (t ω) i j) μ)
    (h : ∀ ω, s ω ≤ t ω) (hp : 0 < μ {ω | s ω < t ω}) :
    rises (average μ (fun ω => pairSite (R ω) (t ω)))
      (average μ (fun ω => pairSite (R ω) (s ω))) := by
  sorry

theorem entry_integrable {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Ω → Mat ι)
    (h : ∀ ω i j, 0 < F ω i j) (hr : ∀ ω i, ∑ j, F ω i j ≤ 1)
    (i j : ι) (hm : AEMeasurable (fun ω => F ω i j) μ) :
    Integrable (fun ω => F ω i j) μ := by
  sorry

theorem site_integrable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → Draw ι)
    (ha : ∀ i j, AEMeasurable (fun ω => sisterSite (f ω) i j) μ)
    (hb : ∀ i j, AEMeasurable (fun ω => crossSite (f ω) i j) μ) :
    SiteIntegrable μ f := by
  sorry

theorem network_rows {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → Draw ι) (h : SiteIntegrable μ f) (i : ι) :
    ∑ j, sisters μ f i j = marginal μ f i ∧ ∑ j, outgroup μ f i j = marginal μ f i := by
  sorry

theorem network_total {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → Draw ι)
    (h : SiteIntegrable μ f) : ∑ i, marginal μ f i = 1 := by
  sorry

theorem network_ceiling {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → Draw ι) (h : SiteIntegrable μ f)
    (x : ι → ℝ) :
    bilinear (sisters μ f) x x ≤ bilinear (diagonal (marginal μ f)) x x := by
  sorry

theorem network_cross_strict {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → Draw ι)
    (h : SiteIntegrable μ f) (x : ι → ℝ) (hx : x ≠ 0) :
    0 < bilinear (outgroup μ f) x x := by
  sorry

theorem network_entry_pos {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → Draw ι)
    (h : SiteIntegrable μ f) (i j : ι) : 0 < sisters μ f i j := by
  sorry

theorem network_block_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → Draw ι) (h : SiteIntegrable μ f)
    (x y : ι → ℝ) :
    0 ≤ blockForm (sisters μ f) (outgroup μ f) (diagonal (marginal μ f)) x y := by
  sorry

theorem network_block_strict {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → Draw ι)
    (h : SiteIntegrable μ f) (x y : ι → ℝ) (hz : x + y ≠ 0) :
    0 < blockForm (sisters μ f) (outgroup μ f) (diagonal (marginal μ f)) x y := by
  sorry

theorem network_positive {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → Draw ι)
    (h : SiteIntegrable μ f) : (sisters μ f).PosDef ∧ (outgroup μ f).PosDef := by
  sorry

theorem network_separation {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω] [Nontrivial ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → Draw ι) (h : SiteIntegrable μ f) : sisters μ f ≠ diagonal (marginal μ f) := by
  sorry

theorem unit_rigidity {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Mat ι} (h : (K - 1).PosSemidef) :
    1 ≤ K.det ∧ (K.det = 1 → K = 1) := by
  sorry

theorem one_le_det_of_sub_one_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Mat ι} (h : (K - 1).PosSemidef) :
    1 ≤ K.det := by
  sorry

theorem schur_rigidity {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Mat ι} {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hB : B.det ≠ 0)
    (hs : (A - B * (Matrix.diagonal p)⁻¹ * Bᴴ).PosSemidef) :
    B.det ^ 2 ≤ A.det * (Matrix.diagonal p).det ∧
      (B.det ^ 2 = A.det * (Matrix.diagonal p).det →
        A = B * (Matrix.diagonal p)⁻¹ * Bᴴ) := by
  sorry

theorem block_schur {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Mat ι} {p : ι → ℝ} (hp : ∀ i, 0 < p i) (ha : Aᵀ = A)
    (h : ∀ x y, 0 ≤ blockForm A B (diagonal p) x y) :
    (A - B * (diagonal p)⁻¹ * Bᴴ).PosSemidef := by
  sorry

theorem block_equality {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Mat ι} {p : ι → ℝ} (hp : ∀ i, 0 < p i)
    (he : A = B * (diagonal p)⁻¹ * Bᴴ)
    (hstrict : ∀ x y, x + y ≠ 0 → 0 < blockForm A B (diagonal p) x y) :
    A = diagonal p := by
  sorry

theorem strict_block_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Mat ι} {p : ι → ℝ} (hp : ∀ i, 0 < p i) (ha : Aᵀ = A)
    (hne : A ≠ diagonal p) (hb : B.det ≠ 0)
    (h : ∀ x y, 0 ≤ blockForm A B (diagonal p) x y)
    (hstrict : ∀ x y, x + y ≠ 0 → 0 < blockForm A B (diagonal p) x y) :
    B.det ^ 2 < A.det * (diagonal p).det := by
  sorry

theorem strict_ceiling {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Mat ι} {p : ι → ℝ} (hp : ∀ i, 0 < p i) (ha : A.PosDef)
    (hne : A ≠ diagonal p) (h : ∀ x, bilinear A x x ≤ bilinear (diagonal p) x x) :
    A.det < (diagonal p).det := by
  sorry

theorem distance_interval {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {A B : Mat ι} {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (ha : 0 < A.det) (hb : 0 < B.det)
    (hc : A.det < (diagonal p).det) (ht : B.det^2 < A.det * (diagonal p).det) :
    0 < logDet p A ∧ logDet p A < 2 * logDet p B := by
  sorry

theorem normalize_interval {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {A B : Mat ι} {p : ι → ℝ}
    (ha : 0 < logDet p A) (hb : logDet p A < 2 * logDet p B) :
    0 < normalizedSister p A B ∧ normalizedSister p A B < 1 / 2 := by
  sorry

theorem network_determinants {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω] [Nontrivial ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → Draw ι) (h : SiteIntegrable μ f) :
    (sisters μ f).det < (diagonal (marginal μ f)).det ∧
    (outgroup μ f).det ^ 2 < (sisters μ f).det * (diagonal (marginal μ f)).det := by
  sorry

theorem network_distances {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω] [Nontrivial ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → Draw ι) (h : SiteIntegrable μ f) :
    0 < logDet (marginal μ f) (sisters μ f) ∧
    logDet (marginal μ f) (sisters μ f) < 2 * logDet (marginal μ f) (outgroup μ f) := by
  sorry

theorem normalized_triangle_strict {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω] [Nontrivial ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → Draw ι) (h : SiteIntegrable μ f) :
    0 < normalizedSister (marginal μ f) (sisters μ f) (outgroup μ f) ∧
    normalizedSister (marginal μ f) (sisters μ f) (outgroup μ f) < 1 / 2 := by
  sorry

theorem attempt_range {lo hi : ℝ} (a : Opportunity lo hi) (h : lo ≤ hi)
    (t : ℝ) (ht : hi ≤ t) : lo ≤ attempt a t ∧ attempt a t ≤ t := by
  sorry

theorem attempt_min {lo hi : ℝ} (a : Opportunity lo hi) (c : ℝ → ℝ) (hc : StrictMono c)
    (s t : ℝ) (hs : hi ≤ s) (ht : s ≤ t) :
    c (attempt a s) = min (c (attempt a t)) (c s) := by
  sorry

theorem path_draw {ι : Type*} [Fintype ι] (u : PathSample ι) :
    ∃ d : Draw ι, d.rate = u.rate ∧ d.γ = u.γ ∧
    (∀ i, outgroupTime d i = u.clock (crossMerger u i)) ∧
    (∀ i j, sisterTime d i j = u.clock (sisterMerger u i j)) := by
  sorry

theorem path_law {ι : Type*} [Fintype ι] [DecidableEq ι] (u : PathSample ι) :
    ∃ d : Draw ι, d.rate.π = u.rate.π ∧ sisterSite d = pathSister u ∧
      crossSite d = pathCross u := by
  sorry

theorem population_law {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → PathSample ι)
    (ha : ∀ i j, AEMeasurable (fun ω => pathSister (u ω) i j) μ)
    (hb : ∀ i j, AEMeasurable (fun ω => pathCross (u ω) i j) μ) :
    ∃ f : Ω → Draw ι, SiteIntegrable μ f ∧ marginal μ f = pathMarginal μ u ∧
      sisters μ f = pathSites μ u ∧ outgroup μ f = pathOutside μ u := by
  sorry

theorem population_marginal {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → PathSample ι)
    (ha : ∀ i j, AEMeasurable (fun ω => pathSister (u ω) i j) μ)
    (hb : ∀ i j, AEMeasurable (fun ω => pathCross (u ω) i j) μ) :
    (∑ i, pathMarginal μ u i = 1) ∧ (∀ i, 0 < pathMarginal μ u i) ∧
    (∀ i, ∑ j, pathSites μ u i j = pathMarginal μ u i ∧
      ∑ j, pathOutside μ u i j = pathMarginal μ u i) := by
  sorry

theorem population_triangle {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω] [Nontrivial ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → PathSample ι)
    (ha : ∀ i j, AEMeasurable (fun ω => pathSister (u ω) i j) μ)
    (hb : ∀ i j, AEMeasurable (fun ω => pathCross (u ω) i j) μ) :
    0 < logDet (pathMarginal μ u) (pathSites μ u) ∧
    logDet (pathMarginal μ u) (pathSites μ u) <
      2 * logDet (pathMarginal μ u) (pathOutside μ u) ∧
    0 < normalizedSister (pathMarginal μ u) (pathSites μ u) (pathOutside μ u) ∧
    normalizedSister (pathMarginal μ u) (pathSites μ u) (pathOutside μ u) < 1 / 2 := by
  sorry

theorem triangle_range {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω] [Nontrivial ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → PathSample ι)
    (ha : ∀ i j, AEMeasurable (fun ω => pathSister (u ω) i j) μ)
    (hb : ∀ i j, AEMeasurable (fun ω => pathCross (u ω) i j) μ) :
    region .triangle (ratio (diagonal (pathMarginal μ u)) (pathSites μ u))
      (ratio (diagonal (pathMarginal μ u)) (pathOutside μ u))
      (ratio (diagonal (pathMarginal μ u)) (pathOutside μ u)) := by
  sorry

theorem factor_positive {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Mat ι} (h : A.PosSemidef) :
    ∃ C : Mat ι, A = Cᴴ * C := by
  sorry

theorem whiten {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Mat ι} (h : A.PosDef) :
    ∃ U : Mat ι, U * A * Uᴴ = 1 ∧ IsUnit U := by
  sorry

theorem determinant_order {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Mat ι} (ha : A.PosDef) (h : (B - A).PosSemidef) :
    A.det ≤ B.det ∧ (A.det = B.det → A = B) := by
  sorry

theorem inverse_order {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Mat ι} (ha : A.PosDef) (hb : B.PosDef)
    (h : (B - A).PosSemidef) : (A⁻¹ - B⁻¹).PosSemidef := by
  sorry

theorem shift_identity {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Mat ι} (ha : A.PosDef) (C : Mat ι) (t : ℝ) :
    (A + t • (Cᴴ * C)).det = A.det * (1 + t • (C * A⁻¹ * Cᴴ)).det := by
  sorry

theorem add_ratio {ι : Type*} [Fintype ι] [DecidableEq ι] {A B U : Mat ι} (ha : A.PosDef) (hb : B.PosDef)
    (hab : (B - A).PosSemidef) (hu : U.PosSemidef) :
    A.det * (B + U).det ≤ B.det * (A + U).det := by
  sorry

theorem determinant_blend {ι : Type*} [Fintype ι] [DecidableEq ι] {A B U : Mat ι} (ha : A.PosDef) (hb : B.PosDef)
    (hab : (B - A).PosSemidef) (hu : U.PosSemidef) (t : ℝ) (ht : 0 < t) :
    A.det * (t • B + U).det ≤ B.det * (t • A + U).det := by
  sorry

theorem chord_product {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (t : ℝ) (ht : 0 ≤ t)
    (ht' : t ≤ 1) (s : Finset ι) :
    (∏ i ∈ s, (1 + t * x i)) ≤ 1 + t * ((∏ i ∈ s, (1 + x i)) - 1) := by
  sorry

theorem eigen_shift {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Mat ι} (h : A.IsHermitian) (t : ℝ) :
    (1 + t • A).det = ∏ i, (1 + t * h.eigenvalues i) := by
  sorry

theorem determinant_chord {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Mat ι} (ha : A.PosDef) (h : (B - A).PosSemidef)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (A + t • (B - A)).det ≤ (1 - t) * A.det + t * B.det := by
  sorry

theorem rises_trans {ι : Type*} {A B C : Mat ι} (h : rises A B) (h' : rises B C) : rises A C := by
  sorry

theorem rises_positive {ι : Type*} {A B : Mat ι} (ha : A.PosDef) (h : rises A B) : B.PosDef := by
  sorry

theorem rises_det {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Mat ι} (ha : A.PosDef) (h : rises A B) : A.det < B.det := by
  sorry

theorem blend_rises {ι : Type*} {G H J : Mat ι} (h : rises H J) {t : ℝ} (ht : 0 < t) :
    rises (blend t G H) (blend t G J) := by
  sorry

theorem blend_between {ι : Type*} {G H : Mat ι} (h : rises G H) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    rises G (blend t G H) ∧ rises (blend t G H) H := by
  sorry

theorem ratio_interval {ι : Type*} [Fintype ι] [DecidableEq ι] {A D : Mat ι} (ha : A.PosDef) (h : rises A D) :
    0 < ratio D A ∧ ratio D A < 1 := by
  sorry

theorem ratio_order {ι : Type*} [Fintype ι] [DecidableEq ι] {A B D : Mat ι} (hd : D.PosDef) (ha : A.PosDef)
    (h : rises A B) : ratio D A < ratio D B := by
  sorry

theorem coordinate_ratio {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {A : Mat ι} {p : ι → ℝ}
    (ha : A.PosDef) (hp : ∀ i, 0 < p i) :
    coordinate (Fintype.card ι) (logDet p A) = ratio (diagonal p) A := by
  sorry

theorem tree_range {ι : Type*} [Fintype ι] [DecidableEq ι] {G H D : Mat ι} (hg : G.PosDef) (hh : rises G H) (hd : rises H D) :
    region .tree (ratio D H) (ratio D G) (ratio D G) := by
  sorry

theorem blend_chord {ι : Type*} [Fintype ι] [DecidableEq ι] {G H D : Mat ι} (hg : G.PosDef) (hh : rises G H)
    (hd : rises H D) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ratio D (blend t G H) < t + (1-t) * ratio D G := by
  sorry

theorem balanced_range {ι : Type*} [Fintype ι] [DecidableEq ι] {G H J D : Mat ι} (hg : G.PosDef)
    (hh : rises G H) (hd : rises H D) (hj : rises G J) (hd' : rises J D)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    region .balanced (ratio D (blend t G H)) (ratio D (blend (1-t) G J)) (ratio D G) := by
  sorry

theorem skew_product {ι : Type*} [Fintype ι] [DecidableEq ι] {G H J D : Mat ι} (hg : G.PosDef) (hh : rises G H)
    (hj : rises H J) (hd : rises J D) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ratio D H * ratio D (blend t G J) < ratio D (blend t G H) := by
  sorry

theorem skew_range {ι : Type*} [Fintype ι] [DecidableEq ι] {G H J D : Mat ι} (hg : G.PosDef) (hh : rises G H)
    (hj : rises H J) (hd : rises J D) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    region .skew (ratio D (blend t G H)) (ratio D (blend t G J)) (ratio D H) := by
  sorry

theorem mean_norm {ι : Type*} [Fintype ι] : unitVector ι ⬝ᵥ unitVector ι = (Fintype.card ι : ℝ) := by
  sorry

theorem contrast_norm {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) (h : i ≠ j) : contrast i j ⬝ᵥ contrast i j = 2 := by
  sorry

theorem contrast_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) : unitVector ι ⬝ᵥ contrast i j = 0 := by
  sorry

theorem projector_rank {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ) (c : ℝ) (h : c*(v ⬝ᵥ v) = 1) :
    (c • vecMulVec v v) * (c • vecMulVec v v) = c • vecMulVec v v ∧
    (c • vecMulVec v v).trace = 1 ∧
    ∀ t : ℝ, (1 + t • (c • vecMulVec v v)).det = 1+t := by
  sorry

theorem mean_projector {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    meanProj ι * meanProj ι = meanProj ι ∧ (meanProj ι).trace = 1 ∧
    ∀ t : ℝ, (1 + t • meanProj ι).det = 1+t := by
  sorry

theorem fast_projector {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) (h : i ≠ j) :
    fastProj i j * fastProj i j = fastProj i j ∧ (fastProj i j).trace = 1 ∧
    ∀ t : ℝ, (1 + t • fastProj i j).det = 1+t := by
  sorry

theorem orthogonal_pair {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    meanProj ι * fastProj i j = 0 ∧ fastProj i j * meanProj ι = 0 := by
  sorry

theorem kernel_det {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ℕ) (hk : Fintype.card ι = m+2) (i j : ι) (h : i ≠ j)
    (x y : ℝ) (hy : 0 < y) : (kernel i j x y).det = x * y ^ m := by
  sorry

theorem kernel_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) : kernel i j 1 1 = 1 := by
  sorry

theorem generator_action {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) (h : i ≠ j) (e : ℝ) :
    generator i j e * meanProj ι = 0 ∧
    generator i j e * fastProj i j = (-1 : ℝ) • fastProj i j ∧
    generator i j e * slowProj i j = (-e) • slowProj i j := by
  sorry

theorem generator_trace {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ℕ) (hk : Fintype.card ι = m+2) (i j : ι) (h : i ≠ j)
    (e : ℝ) : (generator i j e).trace = -scale m e := by
  sorry

theorem generator_row {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) (e : ℝ) :
    generator i j e *ᵥ unitVector ι = 0 := by
  sorry

theorem generator_symmetry {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) (e : ℝ) : (generator i j e)ᵀ = generator i j e := by
  sorry

theorem generator_positive {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) (h : i ≠ j) (e : ℝ) (he : 0 < e) (he' : e ≤ 1)
    (a b : ι) (hab : a ≠ b) : 0 < generator i j e a b := by
  sorry

theorem rate_witness {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ℕ) (hk : Fintype.card ι = m+2) (i j : ι) (h : i ≠ j)
    (e : ℝ) (he : 0 < e) (he' : e ≤ 1) :
    ∃ R : Rate ι, R.π = uniform ι ∧ R.Q = (scale m e)⁻¹ • generator i j e ∧
      R.Q.trace = -1 ∧ (diagonal R.π * R.Q)ᵀ = diagonal R.π * R.Q := by
  sorry

theorem exp_eigenmatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (M P : Mat ι) (x : ℝ) (h : M * P = x • P) :
    NormedSpace.exp M * P = Real.exp x • P := by
  sorry

theorem exp_generator {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) (h : i ≠ j) (e t : ℝ) :
    NormedSpace.exp (t • generator i j e) = kernel i j (Real.exp (-t)) (Real.exp (-e*t)) := by
  sorry

theorem pair_modes {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ℕ) (i j : ι) (h : i ≠ j) (e : ℝ) (he : 0 < e)
    (R : Rate ι) (hp : R.π = uniform ι) (hg : R.Q = (scale m e)⁻¹ • generator i j e)
    (t : ℝ) : pairSite R (scale m e * t / 2) =
      (Fintype.card ι : ℝ)⁻¹ • kernel i j (Real.exp (-t)) (Real.exp (-e*t)) := by
  sorry

theorem ratio_modes {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ℕ) (hk : Fintype.card ι = m+2) (i j : ι) (h : i ≠ j)
    (x y : ℝ) (hy : 0 < y) :
    ratio (diagonal (uniform ι)) ((Fintype.card ι : ℝ)⁻¹ • kernel i j x y) = x * y ^ m := by
  sorry

theorem kernel_mean {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (i j : ι)
    (x y : Ω → ℝ) (hx : Integrable x μ) (hy : Integrable y μ) :
    average μ (fun ω => (Fintype.card ι : ℝ)⁻¹ • kernel i j (x ω) (y ω)) =
      (Fintype.card ι : ℝ)⁻¹ • kernel i j (∫ ω, x ω ∂μ) (∫ ω, y ω ∂μ) := by
  sorry

theorem decay_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (t : Ω → ℝ)
    (ht : ∀ ω, 0 ≤ t ω) (hm : AEMeasurable t μ) (r : ℝ) (hr : 0 < r) :
    Integrable (fun ω => Real.exp (-r*t ω)) μ ∧ 0 < ∫ ω, Real.exp (-r*t ω) ∂μ := by
  sorry

theorem population_ratio {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω] (m : ℕ) (hk : Fintype.card ι = m+2) (i j : ι) (h : i ≠ j)
    (e : ℝ) (he : 0 < e) (R : Rate ι) (hp : R.π = uniform ι)
    (hg : R.Q = (scale m e)⁻¹ • generator i j e)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (t : Ω → ℝ)
    (ht : ∀ ω, 0 ≤ t ω) (hm : AEMeasurable t μ) :
    ratio (diagonal R.π) (average μ (fun ω => pairSite R (scale m e * t ω / 2))) =
    (∫ ω, Real.exp (-(1 : ℝ)*t ω) ∂μ) * (∫ ω, Real.exp (-e*t ω) ∂μ)^m := by
  sorry

theorem mode_integral (N a s : ℝ) (hN : 0 < N) (hs : 0 < s) :
    (∫ t : ℝ in Set.Ioi 0, N⁻¹ * Real.exp (-N⁻¹*t) * Real.exp (-s*(a+t))) = mode N a s := by
  sorry

theorem stretch_integral (r a b w : ℝ) (hr : 0 < r) :
    (∫ t : ℝ in (0 : ℝ)..(b-a), r * Real.exp (-r*t) * Real.exp (-(a+t))) +
      Real.exp (-r*(b-a))*w = stretch r a b w := by
  sorry

theorem mode_inverse {N x : ℝ} (hn : 0 < N) (hx : 0 < x) :
    mode N (age N x) 1 = x := by
  sorry

theorem age_order {N x y : ℝ} (hn : 0 < N) (hx : 0 < x) (h : x < y) :
    age N y < age N x := by
  sorry

theorem age_positive {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    ∃ N, 0 < N ∧ 0 < age N x := by
  sorry

theorem mode_root (m : ℕ) {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ x = a ^ (m+1) := by
  sorry

theorem age_average (f : ℝ → ℝ) {a b : ℝ} (h : a ≤ b) (hf : ContinuousOn f (Set.Icc a b)) :
    ∃ c ∈ Set.Icc a b, f c = (f a + f b)/2 := by
  sorry

theorem mode_bounds {N a s : ℝ} (hn : 0 < N) (ha : 0 < a) (hs : 0 < s) :
    0 < mode N a s ∧ mode N a s < Real.exp (-s*a) ∧ Real.exp (-s*a) < 1 := by
  sorry

theorem mode_order {N a b s : ℝ} (hn : 0 < N) (hab : a < b) (hs : 0 < s) :
    mode N b s < mode N a s := by
  sorry

theorem between_bounds {N a b q s : ℝ} (hn : 0 < N) (ha : 0 < a) (hab : a < b)
    (hq : 0 < q) (hq' : q < 1) (hs : 0 < s) :
    0 < mode N b s ∧ mode N b s < betweenModes N a b q s ∧
      betweenModes N a b q s < q + (1-q) * mode N b s ∧
      q + (1-q) * mode N b s < 1 := by
  sorry

theorem tree_markers {x y : ℝ} (hy : 0 < y) (hyx : y < x) (hx : x < 1) :
    ∃ N a b c d : ℝ, 0 < N ∧ 0 < a ∧ a < b ∧ b < c ∧ c < d ∧
      x = (mode N a 1 + mode N b 1) / 2 ∧ y = (mode N c 1 + mode N d 1) / 2 := by
  sorry

theorem tree_witness (m : ℕ) {x y z : ℝ} (h : region .tree x y z) :
    witness .tree m x y z := by
  sorry

theorem skew_markers {x y z : ℝ} (hx : 0 < x) (hz' : z < 1)
    (hxy : x < y) (hxz : x < z) (h : z*y < x) :
    ∃ N a b T q : ℝ, 0 < N ∧ 0 < a ∧ a < b ∧ b < T ∧ 0 < q ∧ q < 1 ∧
      x = betweenModes N b T q 1 ∧ y = betweenModes N a T q 1 ∧ z = mode N b 1 := by
  sorry

theorem skew_witness (m : ℕ) {x y z : ℝ} (h : region .skew x y z) :
    witness .skew m x y z := by
  sorry

theorem tree_inside (m : ℕ) {x y z : ℝ} (h : witness .tree m x y z) :
    region .tree x y z := by
  sorry

theorem skew_inside (m : ℕ) {x y z : ℝ} (h : witness .skew m x y z) :
    region .skew x y z := by
  sorry

theorem stretch_bounds {r a b w : ℝ} (hr : 0 < r) (hab : a < b) (hw : w ≤ Real.exp (-b)) :
    w < stretch r a b w ∧ stretch r a b w < Real.exp (-a) := by
  sorry

theorem hybrid_bounds {N r s T q : ℝ} (hN : 0 < N) (hr : 0 < r)
    (hs : 0 < s) (ht : s < T) (hq : 0 < q) (hq' : q < 1) :
    betweenModes N s T q 1 ^ 2 < atHybrid N r s T q ∧ atHybrid N r s T q < Real.exp (-s) := by
  sorry

theorem triangle_inside (m : ℕ) {x y z : ℝ} (h : witness .triangle m x y z) :
    region .triangle x y z := by
  sorry

theorem stretch_limit {a b : ℝ} (hab : a < b) {w : ℝ → ℝ} {u : ℝ}
    (hw : Tendsto w atTop (𝓝 u)) :
    Tendsto (fun r => stretch r a b (w r)) atTop (𝓝 (Real.exp (-a))) := by
  sorry

theorem early_limit (N q : ℝ) {a b s T : ℝ} (hab : a < b) (hb : b < s) (ht : s < T) :
    Tendsto (fun r => earlyMean N r a b s T q) atTop (𝓝 ((Real.exp (-a)+Real.exp (-b))/2)) := by
  sorry

theorem early_rate (N q : ℝ) {a b s T x : ℝ} (hab : a < b) (hb : b < s) (ht : s < T)
    (hx : x < Real.exp (-s)) (hl : q^2 * mode N s 1 + (1-q^2) * mode N T 1 < x) :
    ∃ r : ℝ, 0 < r ∧ earlyMean N r a b s T q = x := by
  sorry

theorem triangle_markers {x y : ℝ} (hx : 0 < x) (hx' : x < 1) (hy : 0 < y)
    (hy' : y < 1) (h : y^2 < x) :
    ∃ N s T q : ℝ, 0 < N ∧ 0 < s ∧ s < T ∧ 0 < q ∧ q < 1 ∧
      y = betweenModes N s T q 1 ∧ x < Real.exp (-s) ∧
      q^2 * mode N s 1 + (1-q^2) * mode N T 1 < x := by
  sorry

theorem triangle_witness (m : ℕ) {x y z : ℝ} (h : region .triangle x y z) :
    witness .triangle m x y z := by
  sorry

theorem top_ratio (m : ℕ) {z e : ℝ} (hz : 0 < z) (he : 0 < e) :
    mode e (topAge m z e) 1 * mode e (topAge m z e) e ^ m = z := by
  sorry

theorem balanced_peak (m : ℕ) {z : ℝ} (hz : 0 < z) (q : ℝ) :
    balancedValue m 0 0 (topAge m z 0) q = q + (1-q)*z := by
  sorry

theorem top_continuous (m : ℕ) {z : ℝ} (hz : 0 < z) :
    ContinuousAt (topAge m z) 0 := by
  sorry

theorem balanced_continuous (m : ℕ) {z : ℝ} (hz : 0 < z) (q : ℝ) :
    ContinuousAt (fun e => balancedValue m e 0 (topAge m z e) q) 0 := by
  sorry

theorem balanced_parameters (m : ℕ) {x y z q : ℝ} (hz : 0 < z) (hz' : z < 1)
    (hx : x < q + (1-q)*z) (hy : y < (1-q) + q*z) :
    ∃ e : ℝ, 0 < e ∧ e < 1 ∧ 0 < topAge m z e ∧
      x < balancedValue m e 0 (topAge m z e) q ∧
      y < balancedValue m e 0 (topAge m z e) (1-q) := by
  sorry

theorem balanced_arm (m : ℕ) {e T x : ℝ} (ht : 0 < T) (q : ℝ)
    (hl : mode e T 1 * mode e T e ^ m < x) (hh : x < balancedValue m e 0 T q) :
    ∃ a ∈ Set.Ioo 0 T, balancedValue m e a T q = x := by
  sorry

theorem balanced_witness (m : ℕ) {x y z : ℝ} (h : region .balanced x y z) :
    witness .balanced m x y z := by
  sorry

theorem product_chord (m : ℕ) {x y q : ℝ} (hx : 0 < x) (hx' : x < 1)
    (hy : 0 < y) (hy' : y < 1) (hq : 0 < q) (hq' : q < 1) :
    (q+(1-q)*x) * (q+(1-q)*y)^m ≤ q + (1-q) * (x*y^m) := by
  sorry

theorem balanced_bracket (m : ℕ) {e a T q : ℝ} (he : 0 < e) (ha : 0 < a)
    (ht : a < T) (hq : 0 < q) (hq' : q < 1) :
    mode e T 1 * mode e T e ^ m < balancedValue m e a T q ∧
    balancedValue m e a T q < q + (1-q) * (mode e T 1 * mode e T e ^ m) := by
  sorry

theorem balanced_inside (m : ℕ) {x y z : ℝ} (h : witness .balanced m x y z) :
    region .balanced x y z := by
  sorry

theorem raw_ranges (s : Shape) (m : ℕ) (x y z : ℝ) :
    witness s m x y z ↔ region s x y z := by
  sorry

theorem coordinate_order {k : ℕ} (hk : 0 < k) (a b : ℝ) :
    coordinate k a < coordinate k b ↔ b < a := by
  sorry

theorem coordinate_equal {k : ℕ} (hk : 0 < k) (a b : ℝ) :
    coordinate k a = coordinate k b ↔ a = b := by
  sorry

theorem coordinate_one {k : ℕ} (hk : 0 < k) (a : ℝ) : coordinate k a < 1 ↔ 0 < a := by
  sorry

theorem coordinate_sum (k : ℕ) (a b : ℝ) :
    coordinate k a * coordinate k b = coordinate k (a+b) := by
  sorry

theorem distances_iff (s : Shape) (m : ℕ) (a b c : ℝ) :
    realized s m a b c ↔ cone s a b c ∧
      (s = .balanced → coordinate (m+2) a + coordinate (m+2) b < 1 + coordinate (m+2) c) := by
  sorry

theorem cone_scale (s : Shape) (a b c : ℝ) {t : ℝ} (ht : 0 < t) :
    cone s (t*a) (t*b) (t*c) ↔ cone s a b c := by
  sorry

theorem coordinate_half {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 1 ≤ a) :
    coordinate k a ≤ 1/2 := by
  sorry

theorem normalized_iff (s : Shape) (m : ℕ) (a b c : ℝ) :
    normalized s m a b c ↔ a+b+c = 1 ∧ cone s a b c := by
  sorry

theorem triangle_simplex (m : ℕ) (a : ℝ) :
    normalized .triangle m a ((1-a)/2) ((1-a)/2) ↔ 0 < a ∧ a < 1/2 := by
  sorry

theorem expect_nonneg {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (f : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω) : 0 ≤ expect w f := by
  sorry

theorem expect_sum {Ω : Type*} [Fintype Ω] {κ : Type*} [Fintype κ] (w : Ω → ℝ) (f : κ → Ω → ℝ) :
    expect w (fun ω => ∑ i, f i ω) = ∑ i, expect w (f i) := by
  sorry

theorem expect_square_sum {Ω : Type*} [Fintype Ω] {κ : Type*} [Fintype κ] (w : Ω → ℝ) (f : κ → Ω → ℝ) :
    expect w (fun ω => (∑ i, f i ω) ^ 2) =
      ∑ i, ∑ j, expect w (fun ω => f i ω * f j ω) := by
  sorry

theorem expect_square_add {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (f g : Ω → ℝ) (a : ℝ) :
    expect w (fun ω => (f ω + a * g ω) ^ 2) =
      expect w (fun ω => f ω ^ 2) +
      2 * a * expect w (fun ω => f ω * g ω) +
      a ^ 2 * expect w (fun ω => g ω ^ 2) := by
  sorry

theorem sum_same_or_other {n : ℕ} (i : Fin n) (d a : ℝ) :
    (∑ j : Fin n, if i = j then d else a) = d + ((n : ℝ) - 1) * a := by
  sorry

theorem score_second_moment {ι : Type*} [Fintype ι] [DecidableEq ι] {A B D : Mat ι} {n : ℕ}
    (L : ReplicateLaw A B D n) (x y : ι → ℝ) :
    expect L.weight (fun ω => replicateScore n x y ω ^ 2) =
      (n : ℝ) ^ 2 * blockForm A B D x y +
      (n : ℝ) * (bilinear D x x - bilinear A x x) := by
  sorry

theorem nonneg_of_nat_quadratics (q r : ℝ)
    (h : ∀ n : ℕ, 0 < n → 0 ≤ (n : ℝ) ^ 2 * q + (n : ℝ) * r) : 0 ≤ q := by
  sorry

theorem replicated_block_nonnegative {ι : Type*} [Fintype ι] {A B D : Mat ι} (h : Replicable A B D)
    (x y : ι → ℝ) : 0 ≤ blockForm A B D x y := by
  sorry

theorem bilinear_single {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Mat ι) (i j : ι) :
    bilinear A (Pi.single i 1) (Pi.single j 1) = A i j := by
  sorry

theorem replicated_symmetric {ι : Type*} [Fintype ι] [DecidableEq ι] {A B D : Mat ι} (h : Replicable A B D) :
    A.IsHermitian ∧ D.IsHermitian := by
  sorry

theorem replicated_block_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] {A B D : Mat ι} (h : Replicable A B D) :
    (Matrix.fromBlocks A B Bᴴ D).PosSemidef := by
  sorry

theorem replicated_schur_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Mat ι} {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (h : Replicable A B (Matrix.diagonal p)) :
    (A - B * (Matrix.diagonal p)⁻¹ * Bᴴ).PosSemidef := by
  sorry

theorem replicated_principal_minor_nonnegative {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Mat ι} {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (h : Replicable A B (Matrix.diagonal p))
    (s : Finset ι) :
    0 ≤ ((A - B * (Matrix.diagonal p)⁻¹ * Bᴴ).submatrix
      ((↑) : s → ι) ((↑) : s → ι)).det := by
  sorry

theorem replicated_determinant_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Mat ι} {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hB : B.det ≠ 0)
    (h : Replicable A B (Matrix.diagonal p)) :
    B.det ^ 2 ≤ A.det * (Matrix.diagonal p).det := by
  sorry

theorem replicated_det_pos {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {A B : Mat ι} {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hB : 0 < B.det)
    (h : Replicable A B (Matrix.diagonal p)) : 0 < A.det := by
  sorry

theorem replicated_logDet_bound {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {A B : Mat ι} {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hB : 0 < B.det)
    (h : Replicable A B (Matrix.diagonal p)) :
    logDet p A ≤ 2 * logDet p B := by
  sorry

theorem normalized_sister_le_half {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {A B : Mat ι} {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hB : 0 < B.det)
    (h : Replicable A B (Matrix.diagonal p))
    (hden : 0 < logDet p A + 2 * logDet p B) :
    normalizedSister p A B ≤ 1 / 2 := by
  sorry

theorem beyond_half_not_replicable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {A B : Mat ι} {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hB : 0 < B.det)
    (hden : 0 < logDet p A + 2 * logDet p B)
    (hlarge : 1 / 2 < normalizedSister p A B) :
    ¬Replicable A B (Matrix.diagonal p) := by
  sorry

end LogDetBoundChallenge
