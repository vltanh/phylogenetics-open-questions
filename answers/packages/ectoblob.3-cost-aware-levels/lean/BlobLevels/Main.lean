module

public import BlobLevels.DP
public import BlobLevels.Horizon
public import BlobLevels.Minimax
public import BlobLevels.Template
public import BlobLevels.Selection
public import BlobLevels.Inputs

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Classical

namespace BlobLevels

/-- `lem:grid` Star comparisons at the lower breakpoint. -/
theorem round_beta_down {E : Type*} (score : E → ℝ) (grid : Finset ℝ)
    (beta snap : ℝ) (hgrid : ∀ e, score e ∈ grid)
    (hle : snap ≤ beta) (hmax : ∀ g ∈ grid, g ≤ beta → g ≤ snap) :
    ∀ e, starSurvives (score e) beta ↔ starSurvives (score e) snap := by
  exact BlobLevelsProof.round_beta_down score grid beta snap hgrid hle hmax

/-- `lem:grid` Strict tree rejection at the upper breakpoint. -/
theorem round_alpha_up {I : Type*} (score : I → ℝ) (grid : Finset ℝ)
    (alpha snap : ℝ) (hgrid : ∀ i, score i ∈ grid)
    (hle : alpha ≤ snap) (hmin : ∀ g ∈ grid, alpha ≤ g → snap ≤ g) :
    ∀ i, t1Rejects (score i) alpha ↔ t1Rejects (score i) snap := by
  exact BlobLevelsProof.round_alpha_up score grid alpha snap hgrid hle hmin

/-- `lem:grid` Rounding preserves the chosen edge set. -/
theorem snap_selection (g : Grid) (b : Batch) (late : Bool) (u : Levels)
    (hg : g.covers b) (hu : b.permits u) (s : Scenario) (hs : s ∈ b.data) :
    s.selection late (g.snap u) = s.selection late u := by
  exact BlobLevelsProof.snap_selection g b late u hg hu s hs

/-- `lem:grid` The snapped schedule has the same total risk. -/
theorem schedule_grid (g : Grid) (late : Bool) (bs : List Batch)
    (hg : ∀ b ∈ bs, g.covers b) (us : List Levels) (r : ℝ)
    (hs : Schedule late (0,0) bs us r) :
    Schedule late (0,0) bs (us.map g.snap) r ∧
      ∀ u ∈ us.map g.snap, u ∈ g.states := by
  exact BlobLevelsProof.schedule_grid g late bs hg us r hs

/-- `lem:sweep` The first non-rejection determines the early choice. -/
theorem early_split (α : ℝ) (pre post : List Step) (z : Step) (initial : Edges)
    (hpre : ∀ w ∈ pre, w.1 < α) (hz : α ≤ z.1) :
    pick false α (pre ++ z :: post) initial = z.2 := by
  exact BlobLevelsProof.early_split α pre post z initial hpre hz

/-- `lem:sweep` The late choice when no row rejects. -/
theorem late_start (α : ℝ) (zs : List Step) (initial : Edges)
    (hok : ∀ w ∈ zs, α ≤ w.1) :
    pick true α zs initial = initial := by
  exact BlobLevelsProof.late_start α zs initial hok

/-- `lem:sweep` The last rejection determines the late choice. -/
theorem late_split (α : ℝ) (pre post : List Step) (z u : Step) (initial : Edges)
    (hz : z.1 < α) (hpost : ∀ w ∈ u :: post, α ≤ w.1) :
    pick true α (pre ++ z :: u :: post) initial = u.2 := by
  exact BlobLevelsProof.late_split α pre post z u initial hz hpost

/-- `lem:sweep` Bound on initial survivor sets. -/
theorem survivor_count (s : Scenario) (betas : Finset ℝ) :
    (betas.image s.keep).card ≤ s.edges.card + 1 := by
  exact BlobLevelsProof.survivor_count s betas

/-- `lem:sweep` Bound on tree scores across paths. -/
theorem path_score_count (s : Scenario) (betas : Finset ℝ)
    (hlen : ∀ u ∈ betas, (s.path (s.keep u)).length ≤ s.edges.card + 1) :
    ((betas.image s.keep).biUnion (fun a => ((s.path a).map Prod.fst).toFinset)).card ≤
      (s.edges.card + 1)^2 := by
  exact BlobLevelsProof.path_score_count s betas hlen

/-- `thm:optimal` Suffix minima by adjacent rectangles. -/
theorem suffix_cost_recurrence (rows cols i j : ℕ)
    (cost : ℕ → ℕ → WithTop ℝ) (hi : i < rows) (hj : j < cols) :
    suffixCost rows cols i j cost =
      min (cost i j) (min (suffixCost rows cols (i+1) j cost)
        (suffixCost rows cols i (j+1) cost)) := by
  exact BlobLevelsProof.suffix_cost_recurrence rows cols i j cost hi hj

/-- `thm:optimal` The grid value is a rectangular suffix minimum. -/
theorem indexed_transition (g : Grid) (late : Bool) (b : Batch) (bs : List Batch)
    (rows cols i j : ℕ) (A B : ℕ → ℝ)
    (ha : StrictMonoOn A (Set.Iio rows)) (hb : StrictMonoOn B (Set.Iio cols))
    (hi : i < rows) (hj : j < cols)
    (hgrid : ∀ z, z ∈ g.states ↔ ∃ a < rows, ∃ c < cols, z = (A a, B c)) :
    optimal g late (b :: bs) (A i,B j) = suffixCost rows cols i j
      (fun a c => if b.permits (A a,B c) then
        ↑(b.risk late (A a,B c)) + optimal g late bs (A a,B c) else ⊤) := by
  exact BlobLevelsProof.indexed_transition g late b bs rows cols i j A B ha hb hi hj hgrid

/-- `thm:optimal` Attainment and optimality over real schedules. -/
theorem optimal_schedule (g : Grid) (late : Bool) (bs : List Batch)
    (hg : ∀ b ∈ bs, g.covers b) (us : List Levels) (r : ℝ)
    (hs : Schedule late (0,0) bs us r) :
    ∃ vs v, Schedule late (0,0) bs vs v ∧ (∀ u ∈ vs, u ∈ g.states) ∧
      optimal g late bs (0,0) = v ∧
      ∀ ws w, Schedule late (0,0) bs ws w → v ≤ w := by
  exact BlobLevelsProof.optimal_schedule g late bs hg us r hs

/-- `lem:proposal` Error at a level pair chosen from specified records. -/
theorem proposal_bound {m : ℕ} {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    [Fintype Z] [MeasurableSingletonClass Z] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hm : 0 < m) (X : Fin m → Ω → Z) (hx : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (loss : Z → Levels → ℝ) (risk : Levels → ℝ)
    (hl : ∀ z u, loss z u ∈ Set.Icc (0:ℝ) 1)
    (hr : ∀ i u, (∫ ω, loss (X i ω) u ∂μ) = risk u)
    (q : Proposal m Z) (t : ℝ) (ht : 0 ≤ t) :
    μ.real {ω | let D := fun i => X i ω
      t + 2/(m:ℝ) ≤ |risk (q.atSample D) - empirical D loss (q.atSample D)|} ≤
      2 * Real.exp (-2 * (m:ℝ) * t^2) := by
  exact BlobLevelsProof.proposal_bound μ hm X hx hi loss risk hl hr q t ht

/-- `thm:oracle` Excess risk against a fixed schedule. -/
theorem schedule_oracle {m : ℕ} {Ω Z I Q : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    [Fintype Z] [MeasurableSingletonClass Z] [Fintype I] [Fintype Q]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hm : 0 < m) (X : Fin m → Ω → Z) (hx : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (loss : I → Z → Levels → ℝ) (risk : I → Levels → ℝ)
    (hl : ∀ h z u, loss h z u ∈ Set.Icc (0:ℝ) 1)
    (hr : ∀ i h u, (∫ ω, loss h (X i ω) u ∂μ) = risk h u)
    (q : Q → Proposal m Z) (t : ℝ) (ht : 0 ≤ t) (w : I → ℝ) (hw : ∀ h, 0 ≤ w h)
    (u : Ω → I → Levels) (v : I → Levels)
    (hc : ∀ ω h, ∃ j, u ω h = (q j).atSample (fun i => X i ω))
    (he : ∀ ω, (∑ h, w h * empirical (fun i => X i ω) (loss h) (u ω h)) ≤
      ∑ h, w h * empirical (fun i => X i ω) (loss h) (v h)) :
    μ.real {ω | (∑ h, w h * risk h (v h)) + (2*t + 2/(m:ℝ)) * (∑ h, w h) <
      ∑ h, w h * risk h (u ω h)} ≤
      2 * Fintype.card I * (Fintype.card Q + 1 : ℝ) * Real.exp (-2 * (m:ℝ) * t^2) := by
  exact BlobLevelsProof.schedule_oracle μ hm X hx hi loss risk hl hr q t ht w hw u v hc he

/-- `thm:oracle` Excess risk for coordinates read from sampled rows. -/
theorem template_oracle {m : ℕ} {Ω Z I A B : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    [Fintype Z] [MeasurableSingletonClass Z] [Fintype I] [Fintype A] [Fintype B]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hm : 0 < m) (X : Fin m → Ω → Z) (hx : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (loss : I → Z → Levels → ℝ) (risk : I → Levels → ℝ)
    (hl : ∀ h z u, loss h z u ∈ Set.Icc (0:ℝ) 1)
    (hr : ∀ i h u, (∫ ω, loss h (X i ω) u ∂μ) = risk h u)
    (a : A → Z → ℝ) (b : B → Z → ℝ) (t : ℝ) (ht : 0 ≤ t) (w : I → ℝ) (hw : ∀ h, 0 ≤ w h)
    (u : Ω → I → Levels) (v : I → Levels)
    (ha : ∀ ω h, ∃ i c, (u ω h).1 = a c (X i ω))
    (hb : ∀ ω h, ∃ j c, (u ω h).2 = b c (X j ω))
    (he : ∀ ω, (∑ h, w h * empirical (fun i => X i ω) (loss h) (u ω h)) ≤
      ∑ h, w h * empirical (fun i => X i ω) (loss h) (v h)) :
    μ.real {ω | (∑ h, w h * risk h (v h)) + (2*t + 2/(m:ℝ)) * (∑ h, w h) <
      ∑ h, w h * risk h (u ω h)} ≤
      2 * Fintype.card I * ((m:ℝ)^2 * Fintype.card A * Fintype.card B + 1) * Real.exp (-2 * (m:ℝ) * t^2) := by
  exact BlobLevelsProof.template_oracle μ hm X hx hi loss risk hl hr a b t ht w hw u v ha hb he

/-- `prop:obstruction` Asymmetric losses from a testing gap. -/
theorem weighted_obstruction (falseCost missCost gap fp fn : ℝ)
    (hfalse : 0 < falseCost) (hmiss : 0 < missCost) (htv : 1 - gap ≤ fp + fn) :
    weightedMinimaxBound falseCost missCost gap ≤ max (falseCost * fp) (missCost * fn) := by
  exact BlobLevelsProof.weighted_obstruction falseCost missCost gap fp fn hfalse hmiss htv

/-- `prop:obstruction` Product-law bound for randomized quartet tests. -/
theorem quartet_lower (n : ℕ) (f m δ : ℝ) (hf : 0 < f) (hm : 0 < m)
    (k : Sample n → ℝ) (hk : ∀ x, k x ∈ Set.Icc (0:ℝ) 1) :
    weightedMinimaxBound f m (Real.sqrt ((1+9*δ^2/2)^n-1) / 2) ≤ worst f m k δ := by
  exact BlobLevelsProof.quartet_lower n f m δ hf hm k hk

/-- `prop:obstruction` Attainable minimax value near the star. -/
theorem sharp_minimax (n : ℕ) (f m r : ℝ) (hf : 0 < f) (hm : 0 < m)
    (hr : 0 < r) (_hr' : r ≤ 2/3) :
    (∀ k : Sample n → ℝ, (∀ x, k x ∈ Set.Icc (0:ℝ) 1) →
      ∀ M : ℝ, (∀ δ ∈ Set.Ioo (0:ℝ) r, worst f m k δ ≤ M) → f*m/(f+m) ≤ M) ∧
    (∃ k : Sample n → ℝ, (∀ x, k x ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ δ ∈ Set.Ioo (0:ℝ) r, worst f m k δ = f*m/(f+m)) := by
  exact BlobLevelsProof.sharp_minimax n f m r hf hm hr _hr'

/-- `prop:release` Effect of including a pre-star diagnostic row. -/
theorem post_star_gap (α p : ℝ) (e : Edges) (late : Bool) (h : α < p) (ha : α < 1) :
    pick late α [(p,e),(1,∅)] e = e ∧ pick late α [(1,∅)] ∅ = ∅ := by
  exact BlobLevelsProof.post_star_gap α p e late h ha

/-- `thm:horizon` Adjacent closed bands preserve order when their grids agree on the overlap. -/
theorem ordered_snap (b c : Batch) (g h : Grid) (hg : g.covers b) (hh : h.covers c)
    (ha : b.alpha ≠ none) (hb : c.beta ≠ none)
    (hα : ∀ x ∈ g.comp.nodes, inside (flipBand b.alpha) x →
      inside (flipBand c.alpha) x → x ∈ h.comp.nodes)
    (hβ : ∀ x ∈ h.beta.nodes, inside c.beta x → inside b.beta x → x ∈ g.beta.nodes)
    (u v : Levels) (hu : c.permits u) (hv : b.permits v) (hle : u ≤ v) :
    h.snap u ≤ g.snap v := by
  exact BlobLevelsProof.ordered_snap b c g h hg hh ha hb hα hβ u v hu hv hle

/-- `thm:horizon` A summable cap gives an attaining infinite schedule. -/
theorem infinite_schedule (bs : ℕ → Batch) (late : Bool) (g : ℕ → Grid)
    (hg : ∀ n, (g n).covers (bs n))
    (hsnap : ∀ n u v, (bs (n+1)).permits u → (bs n).permits v →
      u ≤ v → (g (n+1)).snap u ≤ (g n).snap v)
    (cap : ℕ → ℝ) (hs : Summable cap)
    (hc : ∀ n u, (bs n).permits u → |(bs n).risk late u| ≤ cap n)
    (w : ℕ → Levels) (hw : Antitone w) (hp : ∀ n, (bs n).permits (w n)) :
    ∃ x : ℕ → Levels, Antitone x ∧ (∀ n, (bs n).permits (x n) ∧ x n ∈ (g n).states) ∧
      ∀ y : ℕ → Levels, Antitone y → (∀ n, (bs n).permits (y n)) →
        (∑' n, (bs n).risk late (x n)) ≤ ∑' n, (bs n).risk late (y n) := by
  exact BlobLevelsProof.infinite_schedule bs late g hg hsnap cap hs hc w hw hp

/-- `thm:horizon` The remaining cap bounds the loss from prefix optimization. -/
theorem prefix_regret (bs : ℕ → Batch) (late : Bool) (cap : ℕ → ℝ) (hs : Summable cap)
    (hc : ∀ n u, (bs n).permits u → 0 ≤ (bs n).risk late u ∧ (bs n).risk late u ≤ cap n)
    (x y : ℕ → Levels) (hx : ∀ n, (bs n).permits (x n)) (hy : ∀ n, (bs n).permits (y n))
    (N : ℕ) (h : ∑ n ∈ Finset.range N, (bs n).risk late (x n) ≤
      ∑ n ∈ Finset.range N, (bs n).risk late (y n)) :
    (∑' n, (bs n).risk late (x n)) ≤
      (∑' n, (bs n).risk late (y n)) + ∑' n, cap (n+N) := by
  exact BlobLevelsProof.prefix_regret bs late cap hs hc x y hx hy N h

/-- `thm:oracle` Record slots for the score pairs, including endpoints and midpoint rules. -/
theorem slot_bounds (H E m : ℕ) (s : Fin H → Scenario) (betas : Fin H → Finset ℝ)
    (he : ∀ i, (s i).edges.card ≤ E)
    (hlen : ∀ i u, u ∈ betas i →
      ((s i).path ((s i).keep u)).length ≤ (s i).edges.card + 1) :
    let A := (∑ i, (((betas i).image (s i).keep).biUnion
      (fun a => (((s i).path a).map Prod.fst).toFinset)).card) + H*2
    let B := (∑ i, (s i).edges.card) + H*2
    m^2 * (2*A+1) * (2*B+1) ≤
      m^2 * (2*H*((E+1)^2+2)+1) * (2*H*(E+2)+1) := by
  exact BlobLevelsProof.slot_bounds H E m s betas he hlen

end BlobLevels
