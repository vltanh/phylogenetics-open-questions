module
public import QuartetLog.Results
public section
namespace QuartetLogChallenge
open QuartetLog

/-- Lemma 2, all opposite pairs of a bad triangle are resolved. -/
theorem bad_resolved (xv yv xy : Rel) (h : ¬ realizable xv yv xy) :
    pivotPrediction xv yv ≠ none := by
  exact QuartetLog.bad_resolved xv yv xy h

/-- Lemma 2, each local mismatch witnesses a bad triangle. -/
theorem mismatch_bad (xv yv xy p : Rel) (h : pivotPrediction xv yv = some p)
    (diff : p ≠ xy) : ¬ realizable xv yv xy := by
  exact QuartetLog.mismatch_bad xv yv xy p h diff

/-- Lemma 2, existence of an affordable order pivot. -/
theorem affordable_pivot {α : Type} (s : Finset α) (ne : s.Nonempty)
    (cost mass : α → ℚ) (h : ∑ v ∈ s, cost v ≤ 3 * ∑ v ∈ s, mass v) :
    ∃ v ∈ s, cost v ≤ 3 * mass v := by
  exact QuartetLog.affordable_pivot s ne cost mass h

/-- Lemma 2, total charging to removed edge mass. -/
theorem cover_total {α : Type} (nodes : Finset α) (cost mass : α → ℚ)
    (h : ∀ i ∈ nodes, cost i ≤ 3 * mass i) :
    ∑ i ∈ nodes, cost i ≤ 3 * ∑ i ∈ nodes, mass i := by
  exact QuartetLog.cover_total nodes cost mass h

/-- Section 4, unit-cost triangle inequality. -/
theorem mismatch_triangle {α : Type} [DecidableEq α] (x y z : α) :
    mismatch x z ≤ mismatch x y + mismatch y z := by
  exact QuartetLog.mismatch_triangle x y z

/-- Section 4, Hamming metric on complete supports. -/
theorem table_triangle {α β : Type} [DecidableEq β] (rows : Finset α)
    (f g h : α → β) : ∑ i ∈ rows, mismatch (f i) (h i) ≤
    (∑ i ∈ rows, mismatch (f i) (g i)) + ∑ i ∈ rows, mismatch (g i) (h i) := by
  exact QuartetLog.table_triangle rows f g h

/-- Lemma 3, nonpivot forced triplet from ordered classes. -/
theorem spine_by_comparisons (x y z : Nat) :
    spineRow (relation x y) (relation x z) (relation y z) = rowFromRanks x y z := by
  exact QuartetLog.spine_by_comparisons x y z

/-- Lemma 3, identical comparisons on a forced support. -/
theorem forced_agreement (x y z a b c : Nat) (hxy : relation x y = relation a b)
    (hxz : relation x z = relation a c) (hyz : relation y z = relation b c) :
    rowFromRanks x y z = rowFromRanks a b c := by
  exact QuartetLog.forced_agreement x y z a b c hxy hxz hyz

/-- Lemma 4, all paths within a small clade. -/
theorem small_shape_balanced (t : Shape) (cap : Nat) (h : t.size ≤ cap) :
    t.balancedCount cap = t.size := by
  exact QuartetLog.small_shape_balanced t cap h

/-- Lemma 4, number of balanced leaves in a rooted binary shape. -/
theorem many_balanced (t : Shape) (cap : Nat) (large : cap < t.size)
    (upper : t.size ≤ 2 * cap + 1) : cap < t.balancedCount cap := by
  exact QuartetLog.many_balanced t cap large upper

/-- Lemma 4, low-error pivot among balanced leaves. -/
theorem cheap_balanced {α : Type} (s : Finset α) (ne : s.Nonempty)
    (errors : α → ℚ) (m k : ℚ) (positive : 0 < m) (nonneg : 0 ≤ k)
    (large : 3*m ≤ 4*(s.card : ℚ)) (budget : ∑ r ∈ s, errors r ≤ 3*k) :
    ∃ r ∈ s, m * errors r ≤ 4*k := by
  exact QuartetLog.cheap_balanced s ne errors m k positive nonneg large budget

/-- Section 4, fit distance at a good pivot. -/
theorem fit_radius (m k e d factor : ℚ) (hm : 0 ≤ m) (ha : 0 ≤ factor+1)
    (pivot : m*e ≤ 4*k) (fit : d ≤ (factor+1)*e) :
    m*d ≤ 4*(factor+1)*k := by
  exact QuartetLog.fit_radius m k e d factor hm ha pivot fit

/-- Lemma 5, sum of squared true block sizes. -/
theorem small_square_sum {α : Type} (blocks : Finset α) (u : α → ℚ)
    (a : ℚ) (nonneg : ∀ i ∈ blocks, 0 ≤ u i) (maximum : ∀ i ∈ blocks, u i ≤ a) :
    (∑ i ∈ blocks, (u i)^2) ≤ a * ∑ i ∈ blocks, u i := by
  exact QuartetLog.small_square_sum blocks u a nonneg maximum

/-- Lemma 5, packing when the largest group is at most half. -/
theorem packing_small (b a c d : ℚ) (bpos : 0 ≤ b) (small : 2*a ≤ b)
    (incidence : b*b-b*a ≤ 2*d) : c*(b-c) ≤ d := by
  exact QuartetLog.packing_small b a c d bpos small incidence

/-- Lemma 5, packing when the largest group is at least half. -/
theorem packing_large (b a c d : ℚ) (large : b ≤ 2*a) (cap : a ≤ c)
    (cross : a*(b-a) ≤ d) : c*(b-c) ≤ d := by
  exact QuartetLog.packing_large b a c d large cap cross

/-- Lemma 5, strict lower bound on discrepant pairs. -/
theorem packing_gap (m b d : ℚ) (positive : 0 < m) (oversize : 7*m < 8*b)
    (packing : (3*m/4)*(b-3*m/4) ≤ d) : 3*m^2 < 32*d := by
  exact QuartetLog.packing_gap m b d positive oversize packing

/-- Lemma 5, table cost when the good pivot is rejected. -/
theorem rejected_cost (m k d rows factor : ℚ) (hm : 0 < m)
    (packing : 3*m^2 < 32*d) (fit : m*d ≤ 4*(factor+1)*k)
    (table : 6*rows ≤ m^3) : 9*rows < 64*(factor+1)*k := by
  exact QuartetLog.rejected_cost m k d rows factor hm packing fit table

/-- Theorem 1, fractional per-call constant. -/
theorem fractional_charge (cost k : ℚ) (hk : 0 ≤ k)
    (cases' : cost ≤ (1+4*(3+1))*k ∨ 9*cost < 64*(3+1)*k) :
    cost ≤ 29*k := by
  exact QuartetLog.fractional_charge cost k hk cases'

/-- Theorem 1, marked-pair per-call constant. -/
theorem integral_charge (cost k : ℚ) (hk : 0 ≤ k)
    (cases' : cost ≤ (1+4*(9+1))*k ∨ 9*cost < 64*(9+1)*k) :
    cost ≤ 72*k := by
  exact QuartetLog.integral_charge cost k hk cases'

/-- Theorem 1, charging disjoint subproblems at one depth. -/
theorem level_charging {α : Type} (nodes : Finset α) (cost errors : α → ℚ)
    (C k : ℚ) (hC : 0 ≤ C) (localBound : ∀ i ∈ nodes, cost i ≤ C*errors i)
    (budget : ∑ i ∈ nodes, errors i ≤ k) : ∑ i ∈ nodes, cost i ≤ C*k := by
  exact QuartetLog.level_charging nodes cost errors C k hC localBound budget

/-- Theorem 1, summing over recursion depths. -/
theorem rooted_charging (levels : Nat) (cost : Fin levels → ℚ) (C k : ℚ)
    (perLevel : ∀ i, cost i ≤ C*k) : ∑ i, cost i ≤ levels*(C*k) := by
  exact QuartetLog.rooted_charging levels cost C k perLevel

/-- Theorem 1, geometric size decay. -/
theorem path_decay (sizes : Nat → ℚ) (shrink : ∀ i, 8*sizes (i+1) ≤ 7*sizes i)
    (d : Nat) : (8:ℚ)^d * sizes d ≤ (7:ℚ)^d * sizes 0 := by
  exact QuartetLog.path_decay sizes shrink d

/-- Theorem 1, quartet outgroup transfer arithmetic. -/
theorem anchor_transfer (n k e f returned : ℚ) (size : 4 ≤ n) (hf : 0 ≤ f)
    (cheap : n*e ≤ 4*k) (loss : returned ≤ k+(n-3)*(1+f)*e) :
    n*returned ≤ (n+4*(n-3)*(1+f))*k := by
  exact QuartetLog.anchor_transfer n k e f returned size hf cheap loss

/-- Corollary 6, representative and baseline arithmetic. -/
theorem dense_reports (full baseline representative k f : ℚ) (hf : 0 ≤ f)
    (base : baseline ≤ k) (opt : representative ≤ k)
    (returned : full ≤ baseline+f*representative) : full ≤ (f+1)*k := by
  exact QuartetLog.dense_reports full baseline representative k f hf base opt returned

/-- Lemma 2, approximation of the full ordered partition fitter. -/
theorem ordered_fit (n : Nat) (how : Method) (q : RootTable n) (valid : rootValid q)
    (X : Labels n) (r : Fin n) (outside : r ∉ X) (b : Blocks n) (hb : partitions b X) :
    let p := observed q r
    let fitted := fitBlocks how p X
    partitions fitted X ∧ orderCost p X fitted ≤ how.fitFactor * orderCost p X b := by
  exact QuartetLog.ordered_fit n how q valid X r outside b hb

/-- Theorem 1, rooted algorithm on complete labelled triplet data. -/
theorem rooted_algorithm (n : Nat) (how : Method) (q : RootTable n)
    (X : Labels n) (large : 1 ≤ X.card) (valid : ∀ s ⊆ X, s.card = 3 → q s ∈ s)
    (spare : Fin n) (ref : LTree n) (href : ref.on X) (fuel : Nat) (hFuel : X.card ≤ fuel) :
    let t := rootedSolve how q spare fuel X
    t.on X ∧ rootCost q X t ≤ how.localFactor * levelLimit X.card * rootCost q X ref := by
  exact QuartetLog.rooted_algorithm n how q X large valid spare ref href fuel hFuel

/-- Theorem 1, unrooted algorithm on complete labelled quartet data. -/
theorem quartet_algorithm (n : Nat) (large : 4 ≤ n) (how : Method)
    (q : QuartetTable n) (valid : quartetValid q) (spare : Fin n)
    (ref : LTree n) (href : ref.on Finset.univ) :
    let t := quartetSolve how q spare
    t.on Finset.univ ∧ n * quartetCost q Finset.univ t ≤
      (n + 4*(n-3)*(1+how.localFactor*levelLimit (n-1))) * quartetCost q Finset.univ ref := by
  exact QuartetLog.quartet_algorithm n large how q valid spare ref href

end QuartetLogChallenge
