import Mathlib

/- Independent statements. Intentional proof holes occur only in this file. -/

-- BEGIN SHARED DEFINITIONS
set_option autoImplicit false

noncomputable section

namespace RootOptimization

/-- A literal rooted, ordered binary tree; score is insensitive to child order. -/
inductive Tree (α : Type*) where
  | leaf : α → Tree α
  | fork : Tree α → Tree α → Tree α
  deriving DecidableEq, Repr

namespace Tree

def map {α β : Type*} (f : α → β) : Tree α → Tree β
  | .leaf x => .leaf (f x)
  | .fork l r => .fork (map f l) (map f r)

def leaves {α : Type*} : Tree α → List α
  | .leaf x => [x]
  | .fork l r => leaves l ++ leaves r

def contains {α : Type*} [DecidableEq α] : Tree α → α → Bool
  | .leaf a, x => decide (a = x)
  | .fork l r, x => contains l x || contains r x

/-- The pair x,y has a more recent ancestor than either has with z. -/
def displays {α : Type*} [DecidableEq α] : Tree α → α → α → α → Bool
  | .leaf _, _, _, _ => false
  | .fork l r, x, y, z =>
      (contains l x && contains l y && contains r z) ||
      (contains r x && contains r y && contains l z) ||
      displays l x y z || displays r x y z

/-- Root on each edge reached by walking into `inside`, with `outside` attached. -/
def edgeRoots {α : Type*} : Tree α → Tree α → List (Tree α)
  | .leaf a, outside => [.fork (.leaf a) outside]
  | .fork l r, outside =>
      .fork (.fork l r) outside ::
        (edgeRoots l (.fork r outside) ++ edgeRoots r (.fork l outside))

/-- Both walks cover every edge of the underlying unrooted binary tree.
The original root edge occurs twice, harmlessly. -/
def allRoots {α : Type*} : Tree α → List (Tree α)
  | .leaf a => [.leaf a]
  | .fork l r => edgeRoots l r ++ edgeRoots r l

end Tree

/-- Twice the ordinary number of agreeing resolved triplets. -/
def score2 {α : Type*} [Fintype α] [DecidableEq α] (S G : Tree α) : ℕ :=
  ∑ x : α, ∑ y : α, ∑ z : α,
    if x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        S.displays x y z = true ∧ G.displays x y z = true then 1 else 0

def listMax : List ℕ → ℕ
  | [] => 0
  | x :: xs => max x (listMax xs)

def optimizedScore2 {α : Type*} [Fintype α] [DecidableEq α]
    (S G : Tree α) : ℕ :=
  listMax (G.allRoots.map (score2 S))

def quartetOrder (q : Fin 3) : Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  if q = 0 then (0, 1, 2, 3)
  else if q = 1 then (0, 2, 1, 3)
  else (0, 3, 1, 2)

/-- r=0 is the central root, r=1,...,4 the four pendant roots. -/
def quartet (q : Fin 3) (r : Fin 5) : Tree (Fin 4) :=
  let (a,b,c,d) := quartetOrder q
  if r = 0 then .fork (.fork (.leaf a) (.leaf b)) (.fork (.leaf c) (.leaf d))
  else if r = 1 then .fork (.leaf a) (.fork (.leaf b) (.fork (.leaf c) (.leaf d)))
  else if r = 2 then .fork (.leaf b) (.fork (.leaf a) (.fork (.leaf c) (.leaf d)))
  else if r = 3 then .fork (.leaf c) (.fork (.leaf d) (.fork (.leaf a) (.leaf b)))
  else .fork (.leaf d) (.fork (.leaf c) (.fork (.leaf a) (.leaf b)))

def triple (i : Fin 4) : Fin 4 × Fin 4 × Fin 4 :=
  if i = 0 then (0, 1, 2)
  else if i = 1 then (0, 1, 3)
  else if i = 2 then (0, 2, 3)
  else (1, 2, 3)

def agreement (S G : Tree (Fin 4)) (i : Fin 4) : ℕ :=
  let (x,y,z) := triple i
  (if S.displays x y z && G.displays x y z then 1 else 0) +
  (if S.displays x z y && G.displays x z y then 1 else 0) +
  (if S.displays y z x && G.displays y z x then 1 else 0)

def quartetScore (S G : Tree (Fin 4)) : ℕ := ∑ i : Fin 4, agreement S G i

def best (q : Fin 3) (r : Fin 5) (g : Fin 3) : ℕ :=
  listMax (List.ofFn fun j : Fin 5 => quartetScore (quartet q r) (quartet g j))

/-- Macrotriples containing taxon 0 have a copies; the other triple has one. -/
def weightedScore (a : ℕ) (S G : Tree (Fin 4)) : ℕ :=
  ∑ i : Fin 4, (if i = 3 then 1 else a) * agreement S G i

def weightedBest (a : ℕ) (r : Fin 5) (g : Fin 3) : ℕ :=
  listMax (List.ofFn fun j : Fin 5 => weightedScore a (quartet 0 r) (quartet g j))

def expected (p : Fin 3 → ℝ) (q : Fin 3) (r : Fin 5) : ℝ :=
  ∑ g : Fin 3, p g * best q r g

def IsProbability (p : Fin 3 → ℝ) : Prop :=
  (∀ g, 0 ≤ p g) ∧ ∑ g : Fin 3, p g = 1

def IsModal (p : Fin 3 → ℝ) (q : Fin 3) : Prop := ∀ g, p g ≤ p q

def IsMaximizer (p : Fin 3 → ℝ) (q : Fin 3) (r : Fin 5) : Prop :=
  ∀ g s, expected p g s ≤ expected p q r

def sampleScore (xs : List (Fin 3)) (q : Fin 3) (r : Fin 5) : ℕ :=
  (xs.map (best q r)).sum

def SampleMaximizer (xs : List (Fin 3)) (q : Fin 3) (r : Fin 5) : Prop :=
  ∀ g s, sampleScore xs g s ≤ sampleScore xs q r
instance (xs : List (Fin 3)) (q : Fin 3) (r : Fin 5) :
    Decidable (SampleMaximizer xs q r) :=
  inferInstanceAs (Decidable (∀ (g : Fin 3) (s : Fin 5),
    sampleScore xs g s ≤ sampleScore xs q r))


def count (xs : List (Fin 3)) (q : Fin 3) : ℕ :=
  (xs.filter (fun x => decide (x = q))).length

/-- Finite independent categorical law, with exactly m loci. -/
def law {m : ℕ} (p : Fin 3 → ℝ) (xs : Fin m → Fin 3) : ℝ :=
  ∏ i : Fin m, p (xs i)

def eventMass {m : ℕ} (p : Fin 3 → ℝ) (E : (Fin m → Fin 3) → Prop)
    [DecidablePred E] : ℝ := ∑ xs : Fin m → Fin 3, if E xs then law p xs else 0

/-- Survival probability z of both internal populations in the balanced quartet. -/
def mscLaw (z : ℝ) (g : Fin 3) : ℝ :=
  if g = 0 then 1 - 2 * z / 3 else z / 3

/-- The six equally likely first pairs give each of the three splits twice. -/
def ancestralSplit (j : Fin 6) : Fin 3 :=
  if j = 0 ∨ j = 1 then 0 else if j = 2 ∨ j = 3 then 1 else 2

/-- Explicit finite reduction of the balanced quartet MSC: two branch survivals,
followed, only if both survive, by the first root-population pair. -/
def fromEpochs (u v : ℝ) (g : Fin 3) : ℝ :=
  ∑ b : Bool, ∑ c : Bool, ∑ j : Fin 6,
    (if b then u else 1 - u) * (if c then v else 1 - v) / 6 *
      (if (if b && c then ancestralSplit j else 0) = g then 1 else 0)

end RootOptimization

set_option autoImplicit false

noncomputable section

namespace RootOptimization

abbrev Forest := List (Tree (Fin 5))
abbrev RootLaw := List (Tree (Fin 5) × ℚ)

/-- Every merger involving the first lineage, with every other lineage retained. -/
def pairWith (a : Tree (Fin 5)) : Forest → List Forest
  | [] => []
  | b :: bs => (Tree.fork a b :: bs) :: (pairWith a bs).map (fun fs => b :: fs)

/-- All unordered lineage pairs, each exactly once. -/
def pairMerges : Forest → List Forest
  | [] => []
  | a :: fs => pairWith a fs ++ (pairMerges fs).map (fun gs => a :: gs)

/-- Root-population Kingman genealogy: choose an unordered pair uniformly,
merge it, and repeat. Five steps suffice for the five initial lineages. -/
def rootLaw : ℕ → Forest → RootLaw
  | _, [] => []
  | _, [t] => [(t, 1)]
  | 0, _ => []
  | k + 1, a :: b :: fs =>
      let next := pairMerges (a :: b :: fs)
      next.flatMap fun gs =>
        (rootLaw k gs).map fun z => (z.1, z.2 / (next.length : ℚ))

def fiveTruth : Tree (Fin 5) :=
  .fork (.fork (.fork (.leaf 0) (.leaf 1)) (.leaf 2))
    (.fork (.leaf 3) (.leaf 4))

def fiveCompetitor : Tree (Fin 5) :=
  .fork (.leaf 0) (.fork (.leaf 1) (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 4))))

/-- The two possible ABC states after ab has already coalesced, followed by
the seven states after it has not: 0,1,2 mergers on the ABC branch. -/
def leftForest (i : Fin 9) : Forest :=
  if i = 0 then [.fork (.leaf 0) (.leaf 1), .leaf 2]
  else if i = 1 then [.fork (.fork (.leaf 0) (.leaf 1)) (.leaf 2)]
  else if i = 2 then [.leaf 0, .leaf 1, .leaf 2]
  else if i = 3 then [.fork (.leaf 0) (.leaf 1), .leaf 2]
  else if i = 4 then [.fork (.fork (.leaf 0) (.leaf 1)) (.leaf 2)]
  else if i = 5 then [.fork (.leaf 0) (.leaf 2), .leaf 1]
  else if i = 6 then [.fork (.fork (.leaf 0) (.leaf 2)) (.leaf 1)]
  else if i = 7 then [.fork (.leaf 1) (.leaf 2), .leaf 0]
  else [.fork (.fork (.leaf 1) (.leaf 2)) (.leaf 0)]

def rightForest (j : Fin 2) : Forest :=
  if j = 0 then [.leaf 3, .leaf 4] else [.fork (.leaf 3) (.leaf 4)]

/-- u is ab-stem survival, x is ABC-branch survival. -/
def leftWeight (u x : ℝ) (i : Fin 9) : ℝ :=
  if i = 0 then (1 - u) * x
  else if i = 1 then (1 - u) * (1 - x)
  else if i = 2 then u * x ^ 3
  else if i = 3 ∨ i = 5 ∨ i = 7 then u * (x - x ^ 3) / 2
  else u * (2 - 3 * x + x ^ 3) / 6

def rightWeight (y : ℝ) (j : Fin 2) : ℝ := if j = 0 then y else 1 - y

def rootMass (i : Fin 9) (j : Fin 2) : ℚ :=
  ((rootLaw 5 (leftForest i ++ rightForest j)).map Prod.snd).sum

def rootExpectation (S : Tree (Fin 5)) (i : Fin 9) (j : Fin 2) : ℚ :=
  ((rootLaw 5 (leftForest i ++ rightForest j)).map
    (fun z => z.2 * (optimizedScore2 S z.1 : ℚ) / 2)).sum

def rootGap (i : Fin 9) (j : Fin 2) : ℚ :=
  rootExpectation fiveCompetitor i j - rootExpectation fiveTruth i j

def rootGapTable (i : Fin 9) (j : Fin 2) : ℚ :=
  if i = 0 ∨ i = 3 then (if j = 0 then 8 / 3 else 0)
  else if i = 1 ∨ i = 4 then 0
  else if i = 2 then (if j = 0 then 34 / 15 else -(2 / 3))
  else if i = 5 then (if j = 0 then 5 / 3 else -1)
  else if i = 7 then (if j = 0 then 1 else -1)
  else -1

def fiveExpected (u x y : ℝ) (S : Tree (Fin 5)) : ℝ :=
  ∑ i : Fin 9, ∑ j : Fin 2,
    leftWeight u x i * rightWeight y j * (rootExpectation S i j : ℝ)

end RootOptimization
-- END SHARED DEFINITIONS

set_option autoImplicit false

namespace RootOptimizationChallenge

open RootOptimization

/-- Section 2: literal root genealogy laws are valid finite probability laws -/
theorem root_law_valid (i : Fin 9) (j : Fin 2) :
    (rootLaw 5 (leftForest i ++ rightForest j)).all (fun z => decide
      (0 ≤ z.2 ∧ z.1.leaves.Nodup ∧ z.1.leaves.toFinset = Finset.univ)) = true ∧
      rootMass i j = 1 := by
  sorry

/-- Theorem 1 proof: all eighteen conditional root-optimized score differences -/
theorem root_gap_table (i : Fin 9) (j : Fin 2) : rootGap i j = rootGapTable i j := by
  sorry

/-- Section 2: normalization of the left branch transition law -/
theorem left_mass (u x : ℝ) : ∑ i : Fin 9, leftWeight u x i = 1 := by
  sorry

/-- Section 2: normalization of the right branch transition law -/
theorem right_mass (y : ℝ) : ∑ j : Fin 2, rightWeight y j = 1 := by
  sorry

/-- Section 2: nonnegative left branch transition probabilities -/
theorem left_nonnegative (u x : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (i : Fin 9) : 0 ≤ leftWeight u x i := by
  sorry

/-- Section 2: nonnegative right branch transition probabilities -/
theorem right_nonnegative (y : ℝ) (hy : 0 ≤ y) (hy1 : y ≤ 1) (j : Fin 2) :
    0 ≤ rightWeight y j := by
  sorry

/-- Section 2: normalization of the complete five-taxon finite process -/
theorem five_law_normalized (u x y : ℝ) :
    (∑ i : Fin 9, ∑ j : Fin 2,
      leftWeight u x i * rightWeight y j * (rootMass i j : ℝ)) = 1 := by
  sorry

/-- Theorem 1: exact three-parameter advantage polynomial -/
theorem five_advantage (u x y : ℝ) :
    fiveExpected u x y fiveCompetitor - fiveExpected u x y fiveTruth =
      (40 * x * y + u * (15 * x * y - 11 * x ^ 3 * y - 10)) / 15 := by
  sorry

/-- Theorem 1: uniform advantage at least 49/240 -/
theorem five_uniform_advantage (u x y : ℝ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hx0 : 1 / 2 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 1 / 2 ≤ y) (hy1 : y ≤ 1) :
    49 / 240 ≤ fiveExpected u x y fiveCompetitor -
      fiveExpected u x y fiveTruth := by
  sorry

/-- Theorem 1: equality on the closed-box boundary -/
theorem five_gap_sharp_boundary :
    fiveExpected 1 (1 / 2) (1 / 2) fiveCompetitor -
      fiveExpected 1 (1 / 2) (1 / 2) fiveTruth = 49 / 240 := by
  sorry

/-- Theorem 1: positive-length witness with advantage 3163/4800 -/
theorem five_point_gap :
    fiveExpected (1 / 60) (1 / 2) (1 / 2) fiveCompetitor -
      fiveExpected (1 / 60) (1 / 2) (1 / 2) fiveTruth = 3163 / 4800 := by
  sorry

/-- Corollary 2: deterministic comparison of two convergent score sequences -/
theorem eventually_score_lt {a b : ℕ → ℝ} {A B : ℝ}
    (ha : Filter.Tendsto a Filter.atTop (nhds A))
    (hb : Filter.Tendsto b Filter.atTop (nhds B)) (hAB : A < B) :
    ∀ᶠ n in Filter.atTop, a n < b n := by
  sorry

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
  sorry

/-- Theorem 3: all quartet root-optimization scores -/
theorem best_table (q : Fin 3) (r : Fin 5) (g : Fin 3) :
    best q r g = if q = g then 4 else if r = 0 then 1 else 3 := by
  sorry

/-- Theorem 3: literal edge-root enumeration and doubled score normalization -/
theorem raw_best_table (q : Fin 3) (r : Fin 5) (g : Fin 3) :
    optimizedScore2 (quartet q r) (quartet g 0) = 2 * best q r g := by
  sorry

/-- Theorem 3: balanced-root expectation for an arbitrary quartet law -/
theorem expected_balanced (p : Fin 3 → ℝ) (hp : ∑ g : Fin 3, p g = 1)
    (q : Fin 3) : expected p q 0 = 1 + 3 * p q := by
  sorry

/-- Theorem 3: pendant-root expectation for an arbitrary quartet law -/
theorem expected_pendant (p : Fin 3 → ℝ) (hp : ∑ g : Fin 3, p g = 1)
    (q : Fin 3) (r : Fin 5) (hr : r ≠ 0) : expected p q r = 3 + p q := by
  sorry

/-- Theorem 3: complete maximizer characterization, including every tie -/
theorem maximizer_iff (p : Fin 3 → ℝ) (hp : IsProbability p)
    (q : Fin 3) (r : Fin 5) :
    IsMaximizer p q r ↔ IsModal p q ∧ (r ≠ 0 ∨ p q = 1) := by
  sorry

/-- Theorem 4: balanced-root score for every finite profile -/
theorem sample_balanced (xs : List (Fin 3)) (q : Fin 3) :
    sampleScore xs q 0 = xs.length + 3 * count xs q := by
  sorry

/-- Theorem 4: pendant-root score for every finite profile -/
theorem sample_pendant (xs : List (Fin 3)) (q : Fin 3) (r : Fin 5)
    (hr : r ≠ 0) : sampleScore xs q r = 3 * xs.length + count xs q := by
  sorry

/-- Theorem 4: exact advantage from every discordant locus -/
theorem sample_root_gap (xs : List (Fin 3)) (q : Fin 3) :
    sampleScore xs q 1 = sampleScore xs q 0 + 2 * (xs.length - count xs q) := by
  sorry

/-- Theorem 4: balanced-root maximizer iff every observed quartet agrees -/
theorem sample_balanced_max_iff (xs : List (Fin 3)) (q : Fin 3) :
    SampleMaximizer xs q 0 ↔ ∀ x ∈ xs, x = q := by
  sorry

/-- Theorem 4 proof: nonnegative independent-locus product law -/
theorem law_nonnegative {m : ℕ} (p : Fin 3 → ℝ) (hp : IsProbability p)
    (xs : Fin m → Fin 3) : 0 ≤ law p xs := by
  sorry

/-- Theorem 4 proof: normalized independent-locus product law -/
theorem law_normalized (p : Fin 3 → ℝ) (hp : IsProbability p) (m : ℕ) :
    ∑ xs : Fin m → Fin 3, law p xs = 1 := by
  sorry

/-- Theorem 4: exact probability that the balanced candidate is among maximizers -/
theorem balanced_success_mass (p : Fin 3 → ℝ) (q : Fin 3) (m : ℕ) :
    eventMass p (fun xs : Fin m → Fin 3 =>
      SampleMaximizer (List.ofFn xs) q 0) = (p q) ^ m := by
  sorry

/-- Theorem 4: that probability tends to zero for every nondegenerate law -/
theorem balanced_success_tends_zero (p : Fin 3 → ℝ) (hp : IsProbability p)
    (q : Fin 3) (hq : p q < 1) :
    Filter.Tendsto (fun m : ℕ => eventMass p (fun xs : Fin m → Fin 3 =>
      SampleMaximizer (List.ofFn xs) q 0)) Filter.atTop (nhds 0) := by
  sorry

/-- Corollary 5: explicit two-population/ancestral-pair finite MSC law -/
theorem epochs_give_msc (u v : ℝ) (g : Fin 3) : fromEpochs u v g = mscLaw (u * v) g := by
  sorry

/-- Corollary 5: the MSC quartet probabilities form a probability law -/
theorem msc_probability (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    IsProbability (mscLaw z) := by
  sorry

/-- Corollary 5: expected root advantage 4z/3 -/
theorem msc_root_gap (z : ℝ) :
    expected (mscLaw z) 0 1 - expected (mscLaw z) 0 0 = 4 * z / 3 := by
  sorry

/-- Corollary 5: exact finite-sample MSC success-event probability -/
theorem msc_success_mass (z : ℝ) (m : ℕ) :
    eventMass (mscLaw z) (fun xs : Fin m → Fin 3 =>
      SampleMaximizer (List.ofFn xs) 0 0) = (1 - 2 * z / 3) ^ m := by
  sorry

/-- Corollary 5: the true balanced root is excluded with probability tending to one -/
theorem msc_success_tends_zero (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) :
    Filter.Tendsto (fun m : ℕ => eventMass (mscLaw z) (fun xs : Fin m → Fin 3 =>
      SampleMaximizer (List.ofFn xs) 0 0)) Filter.atTop (nhds 0) := by
  sorry

/-- Corollary 5: every finite nonnegative branch-length pair has positive survival -/
theorem finite_lengths_give_positive_survival (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 < Real.exp (-(x + y)) ∧ Real.exp (-(x + y)) ≤ 1 := by
  sorry

/-- Section 4. Triplet separation at a median with nonempty sides -/
theorem median_product_bound (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    a + b + c - 2 ≤ a * b * c := by
  sorry

/-- Section 4. Radius of an optimal rooting profile around a selected gene root -/
theorem anchor_radius {ι : Type} (loci : Finset ι) (hne : loci.Nonempty)
    (cost : ι → ℕ) (dist : ι → ι → ℕ)
    (htri : ∀ i ∈ loci, ∀ j ∈ loci, dist i j ≤ cost i + cost j) :
    ∃ i ∈ loci, ∑ j ∈ loci, dist i j ≤ 2 * ∑ j ∈ loci, cost j := by
  sorry

/-- Section 4. Limit on deviations from nearest roots -/
theorem deviation_budget {ι : Type} (jobs : Finset ι) (K sep : ℕ)
    (near chosen : ι → ℕ)
    (hmin : ∀ i ∈ jobs, near i ≤ chosen i)
    (hsep : ∀ i ∈ jobs, sep ≤ near i + chosen i)
    (hcost : ∑ i ∈ jobs, chosen i ≤ 2*K) :
    jobs.card * sep ≤ 4*K := by
  sorry

/-- Section 4. Quadratic error from centered orthogonal draws -/
theorem sample_energy {ι Ω : Type} (draws : Finset ι) (seeds : Finset Ω)
    (x : ι → Ω → ℝ)
    (horth : ∀ i ∈ draws, ∀ j ∈ draws, i ≠ j → ∑ w ∈ seeds, x i w * x j w = 0) :
    ∑ w ∈ seeds, (∑ i ∈ draws, x i w)^2 =
      ∑ i ∈ draws, ∑ w ∈ seeds, (x i w)^2 := by
  sorry

/-- Section 4. Regret of empirical optimization on a root cover -/
theorem proxy_regret (δ opt proxy chosen estProxy estChosen : ℝ)
    (hd : 0 < δ) (hcover : opt ≤ proxy + δ) (hpick : estProxy ≤ estChosen) :
    2 * δ * (opt - chosen) ≤
      4 * δ^2 + (estProxy - proxy)^2 + (estChosen - chosen)^2 := by
  sorry

/-- Section 4. Simultaneous approximation from a mean energy bound -/
theorem common_sample {Ω : Type} (seeds : Finset Ω) (hne : seeds.Nonempty)
    (loss energy : Ω → ℝ) (δ m : ℝ) (hd : 0 < δ)
    (hreg : ∀ w ∈ seeds, 2 * δ * loss w ≤ 4 * m * δ^2 + 2 * energy w)
    (hbudget : ∑ w ∈ seeds, energy w ≤ ∑ _w ∈ seeds, m * δ^2) :
    ∃ w ∈ seeds, loss w ≤ 3 * m * δ := by
  sorry

end RootOptimizationChallenge
