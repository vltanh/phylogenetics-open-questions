import RootOptimization.Main

set_option autoImplicit false

namespace RootOptimizationChallenge

open RootOptimization

/-- Section 2: literal root genealogy laws are valid finite probability laws -/
theorem root_law_valid (i : Fin 9) (j : Fin 2) :
    (rootLaw 5 (leftForest i ++ rightForest j)).all (fun z => decide
      (0 ≤ z.2 ∧ z.1.leaves.Nodup ∧ z.1.leaves.toFinset = Finset.univ)) = true ∧
      rootMass i j = 1 := by
  exact RootOptimization.root_law_valid (i := i) (j := j)

/-- Theorem 1 proof: all eighteen conditional root-optimized score differences -/
theorem root_gap_table (i : Fin 9) (j : Fin 2) : rootGap i j = rootGapTable i j := by
  exact RootOptimization.root_gap_table (i := i) (j := j)

/-- Section 2: normalization of the left branch transition law -/
theorem left_mass (u x : ℝ) : ∑ i : Fin 9, leftWeight u x i = 1 := by
  exact RootOptimization.left_mass (u := u) (x := x)

/-- Section 2: normalization of the right branch transition law -/
theorem right_mass (y : ℝ) : ∑ j : Fin 2, rightWeight y j = 1 := by
  exact RootOptimization.right_mass (y := y)

/-- Section 2: nonnegative left branch transition probabilities -/
theorem left_nonnegative (u x : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (i : Fin 9) : 0 ≤ leftWeight u x i := by
  exact RootOptimization.left_nonnegative (u := u) (x := x) (hu := hu) (hu1 := hu1) (hx := hx) (hx1 := hx1) (i := i)

/-- Section 2: nonnegative right branch transition probabilities -/
theorem right_nonnegative (y : ℝ) (hy : 0 ≤ y) (hy1 : y ≤ 1) (j : Fin 2) :
    0 ≤ rightWeight y j := by
  exact RootOptimization.right_nonnegative (y := y) (hy := hy) (hy1 := hy1) (j := j)

/-- Section 2: normalization of the complete five-taxon finite process -/
theorem five_law_normalized (u x y : ℝ) :
    (∑ i : Fin 9, ∑ j : Fin 2,
      leftWeight u x i * rightWeight y j * (rootMass i j : ℝ)) = 1 := by
  exact RootOptimization.five_law_normalized (u := u) (x := x) (y := y)

/-- Theorem 1: exact three-parameter advantage polynomial -/
theorem five_advantage (u x y : ℝ) :
    fiveExpected u x y fiveCompetitor - fiveExpected u x y fiveTruth =
      (40 * x * y + u * (15 * x * y - 11 * x ^ 3 * y - 10)) / 15 := by
  exact RootOptimization.five_advantage (u := u) (x := x) (y := y)

/-- Theorem 1: uniform advantage at least 49/240 -/
theorem five_uniform_advantage (u x y : ℝ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hx0 : 1 / 2 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 1 / 2 ≤ y) (hy1 : y ≤ 1) :
    49 / 240 ≤ fiveExpected u x y fiveCompetitor -
      fiveExpected u x y fiveTruth := by
  exact RootOptimization.five_uniform_advantage (u := u) (x := x) (y := y) (hu0 := hu0) (hu1 := hu1) (hx0 := hx0) (hx1 := hx1) (hy0 := hy0) (hy1 := hy1)

/-- Theorem 1: equality on the closed-box boundary -/
theorem five_gap_sharp_boundary :
    fiveExpected 1 (1 / 2) (1 / 2) fiveCompetitor -
      fiveExpected 1 (1 / 2) (1 / 2) fiveTruth = 49 / 240 := by
  exact RootOptimization.five_gap_sharp_boundary

/-- Theorem 1: positive-length witness with advantage 3163/4800 -/
theorem five_point_gap :
    fiveExpected (1 / 60) (1 / 2) (1 / 2) fiveCompetitor -
      fiveExpected (1 / 60) (1 / 2) (1 / 2) fiveTruth = 3163 / 4800 := by
  exact RootOptimization.five_point_gap

/-- Corollary 2: deterministic comparison of two convergent score sequences -/
theorem eventually_score_lt {a b : ℕ → ℝ} {A B : ℝ}
    (ha : Filter.Tendsto a Filter.atTop (nhds A))
    (hb : Filter.Tendsto b Filter.atTop (nhds B)) (hAB : A < B) :
    ∀ᶠ n in Filter.atTop, a n < b n := by
  exact RootOptimization.eventually_score_lt (a := a) (b := b) (A := A) (B := B) (ha := ha) (hb := hb) (hAB := hAB)

/-- Corollary 2: eventual wrong-root preference under explicit score convergence -/
theorem eventually_five_wrong_root (u x y : ℝ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hx0 : 1 / 2 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 1 / 2 ≤ y) (hy1 : y ≤ 1)
    {truthScores rivalScores : ℕ → ℝ}
    (htruth : Filter.Tendsto truthScores Filter.atTop
      (nhds (fiveExpected u x y fiveTruth)))
    (hrival : Filter.Tendsto rivalScores Filter.atTop
      (nhds (fiveExpected u x y fiveCompetitor))) :
    ∀ᶠ n in Filter.atTop, truthScores n < rivalScores n := by
  exact RootOptimization.eventually_five_wrong_root (u := u) (x := x) (y := y) (hu0 := hu0) (hu1 := hu1) (hx0 := hx0) (hx1 := hx1) (hy0 := hy0) (hy1 := hy1) (truthScores := truthScores) (rivalScores := rivalScores) (htruth := htruth) (hrival := hrival)

/-- Theorem 3: all quartet root-optimization scores -/
theorem best_table (q : Fin 3) (r : Fin 5) (g : Fin 3) :
    best q r g = if q = g then 4 else if r = 0 then 1 else 3 := by
  exact RootOptimization.best_table (q := q) (r := r) (g := g)

/-- Theorem 3: literal edge-root enumeration and doubled score normalization -/
theorem raw_best_table (q : Fin 3) (r : Fin 5) (g : Fin 3) :
    optimizedScore2 (quartet q r) (quartet g 0) = 2 * best q r g := by
  exact RootOptimization.raw_best_table (q := q) (r := r) (g := g)

/-- Theorem 3: balanced-root expectation for an arbitrary quartet law -/
theorem expected_balanced (p : Fin 3 → ℝ) (hp : ∑ g : Fin 3, p g = 1)
    (q : Fin 3) : expected p q 0 = 1 + 3 * p q := by
  exact RootOptimization.expected_balanced (p := p) (hp := hp) (q := q)

/-- Theorem 3: pendant-root expectation for an arbitrary quartet law -/
theorem expected_pendant (p : Fin 3 → ℝ) (hp : ∑ g : Fin 3, p g = 1)
    (q : Fin 3) (r : Fin 5) (hr : r ≠ 0) : expected p q r = 3 + p q := by
  exact RootOptimization.expected_pendant (p := p) (hp := hp) (q := q) (r := r) (hr := hr)

/-- Theorem 3: complete maximizer characterization, including every tie -/
theorem maximizer_iff (p : Fin 3 → ℝ) (hp : IsProbability p)
    (q : Fin 3) (r : Fin 5) :
    IsMaximizer p q r ↔ IsModal p q ∧ (r ≠ 0 ∨ p q = 1) := by
  exact RootOptimization.maximizer_iff (p := p) (hp := hp) (q := q) (r := r)

/-- Theorem 4: balanced-root score for every finite profile -/
theorem sample_balanced (xs : List (Fin 3)) (q : Fin 3) :
    sampleScore xs q 0 = xs.length + 3 * count xs q := by
  exact RootOptimization.sample_balanced (xs := xs) (q := q)

/-- Theorem 4: pendant-root score for every finite profile -/
theorem sample_pendant (xs : List (Fin 3)) (q : Fin 3) (r : Fin 5)
    (hr : r ≠ 0) : sampleScore xs q r = 3 * xs.length + count xs q := by
  exact RootOptimization.sample_pendant (xs := xs) (q := q) (r := r) (hr := hr)

/-- Theorem 4: exact advantage from every discordant locus -/
theorem sample_root_gap (xs : List (Fin 3)) (q : Fin 3) :
    sampleScore xs q 1 = sampleScore xs q 0 + 2 * (xs.length - count xs q) := by
  exact RootOptimization.sample_root_gap (xs := xs) (q := q)

/-- Theorem 4: balanced-root maximizer iff every observed quartet agrees -/
theorem sample_balanced_max_iff (xs : List (Fin 3)) (q : Fin 3) :
    SampleMaximizer xs q 0 ↔ ∀ x ∈ xs, x = q := by
  exact RootOptimization.sample_balanced_max_iff (xs := xs) (q := q)

/-- Theorem 4 proof: nonnegative independent-locus product law -/
theorem law_nonnegative {m : ℕ} (p : Fin 3 → ℝ) (hp : IsProbability p)
    (xs : Fin m → Fin 3) : 0 ≤ law p xs := by
  exact RootOptimization.law_nonnegative (m := m) (p := p) (hp := hp) (xs := xs)

/-- Theorem 4 proof: normalized independent-locus product law -/
theorem law_normalized (p : Fin 3 → ℝ) (hp : IsProbability p) (m : ℕ) :
    ∑ xs : Fin m → Fin 3, law p xs = 1 := by
  exact RootOptimization.law_normalized (p := p) (hp := hp) (m := m)

/-- Theorem 4: exact probability that the balanced candidate is among maximizers -/
theorem balanced_success_mass (p : Fin 3 → ℝ) (q : Fin 3) (m : ℕ) :
    eventMass p (fun xs : Fin m → Fin 3 =>
      SampleMaximizer (List.ofFn xs) q 0) = (p q) ^ m := by
  exact RootOptimization.balanced_success_mass (p := p) (q := q) (m := m)

/-- Theorem 4: that probability tends to zero for every nondegenerate law -/
theorem balanced_success_tends_zero (p : Fin 3 → ℝ) (hp : IsProbability p)
    (q : Fin 3) (hq : p q < 1) :
    Filter.Tendsto (fun m : ℕ => eventMass p (fun xs : Fin m → Fin 3 =>
      SampleMaximizer (List.ofFn xs) q 0)) Filter.atTop (nhds 0) := by
  exact RootOptimization.balanced_success_tends_zero (p := p) (hp := hp) (q := q) (hq := hq)

/-- Corollary 5: explicit two-population/ancestral-pair finite MSC law -/
theorem epochs_give_msc (u v : ℝ) (g : Fin 3) : fromEpochs u v g = mscLaw (u * v) g := by
  exact RootOptimization.epochs_give_msc (u := u) (v := v) (g := g)

/-- Corollary 5: the MSC quartet probabilities form a probability law -/
theorem msc_probability (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    IsProbability (mscLaw z) := by
  exact RootOptimization.msc_probability (z := z) (hz := hz) (hz1 := hz1)

/-- Corollary 5: expected root advantage 4z/3 -/
theorem msc_root_gap (z : ℝ) :
    expected (mscLaw z) 0 1 - expected (mscLaw z) 0 0 = 4 * z / 3 := by
  exact RootOptimization.msc_root_gap (z := z)

/-- Corollary 5: exact finite-sample MSC success-event probability -/
theorem msc_success_mass (z : ℝ) (m : ℕ) :
    eventMass (mscLaw z) (fun xs : Fin m → Fin 3 =>
      SampleMaximizer (List.ofFn xs) 0 0) = (1 - 2 * z / 3) ^ m := by
  exact RootOptimization.msc_success_mass (z := z) (m := m)

/-- Corollary 5: the true balanced root is excluded with probability tending to one -/
theorem msc_success_tends_zero (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) :
    Filter.Tendsto (fun m : ℕ => eventMass (mscLaw z) (fun xs : Fin m → Fin 3 =>
      SampleMaximizer (List.ofFn xs) 0 0)) Filter.atTop (nhds 0) := by
  exact RootOptimization.msc_success_tends_zero (z := z) (hz := hz) (hz1 := hz1)

/-- Corollary 5: every finite nonnegative branch-length pair has positive survival -/
theorem finite_lengths_give_positive_survival (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 < Real.exp (-(x + y)) ∧ Real.exp (-(x + y)) ≤ 1 := by
  exact RootOptimization.finite_lengths_give_positive_survival (x := x) (y := y) (hx := hx) (hy := hy)

end RootOptimizationChallenge
