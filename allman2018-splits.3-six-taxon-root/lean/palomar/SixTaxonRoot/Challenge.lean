module

public import Mathlib.Data.Real.Basic
public import Mathlib.Data.List.Range
public import Mathlib.Data.List.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! A finite Kingman experiment for the six-taxon species tree
`(((a,b):tx,(c,d):ty):tw,(e,f):tz)`. Taxon sets are the six-bit
masks 1, 2, 4, 8, 16, 32. A state is the list of extant disjoint
lineages. Each unordered pair merges with equal probability.
No split-probability formula is assumed by these definitions. -/
@[expose] public section

namespace SixTaxonRoot

/-- Every unordered pair merge, each exactly once. -/
def merges : List ℕ → List (List ℕ)
  | [] => []
  | a :: rest =>
    (rest.zipIdx.map fun (b, j) => (a ||| b) :: rest.eraseIdx j) ++
      (merges rest).map (a :: ·)

/-- Number of unordered pairs of distinct lineages. -/
def pairCount (k : ℕ) : ℕ := k * (k - 1) / 2

/-- Numbers of complete Kingman merger histories. -/
def histories : ℕ → ℕ
  | 0 => 1
  | n + 1 => if n = 0 then 1 else (pairCount (n + 1)) * histories n

/-- The target split has appeared as a rooted clade or its complement. -/
def hit (target : ℕ) (p : List ℕ) : Bool :=
  p.contains target || p.contains (63 ^^^ target)

/-- Successful root histories when all lineages are pure target/non-target
lineages. Cross-color mergers destroy the split, so only the two within-color
terms contribute. Once either side has one lineage, the split has appeared. -/
def colorCount : ℕ → ℕ → ℕ → ℕ
  | 0, a, b => if a ≤ 1 ∨ b ≤ 1 then histories (a + b) else 0
  | fuel + 1, a, b =>
    if a ≤ 1 ∨ b ≤ 1 then histories (a + b)
    else pairCount a * colorCount fuel (a - 1) b +
      pairCount b * colorCount fuel a (b - 1)

/-- Exact root absorption by the two-color Kingman recursion. A lineage
meeting both split sides prevents their future monophyly unless the split
has already appeared. All states used here partition the six taxa. -/
def rootCount (fuel target : ℕ) (p : List ℕ) (seen : Bool) : ℕ :=
  if seen || hit target p then histories p.length
  else if p.any (fun a => (a &&& target) != 0 && (a &&& (63 ^^^ target)) != 0) then 0
  else colorCount fuel
    (p.filter fun a => (a &&& target) != 0).length
    (p.filter fun a => (a &&& (63 ^^^ target)) != 0).length

/-- Count histories with exactly `n` mergers below the root, followed by
complete coalescence above it. The outside cherry's lineages are `r`. -/
def jumpCount : ℕ → ℕ → List ℕ → List ℕ → Bool → ℕ
  | 0, target, p, r, seen => rootCount 6 target (p ++ r) seen
  | n + 1, target, p, r, seen =>
    ((merges p).map fun q => jumpCount n target q r (seen || hit target (p ++ r))).sum

/-- Number of `n` successive pair choices starting with `k` lineages. -/
def partialHistories : ℕ → ℕ → ℕ
  | _, 0 => 1
  | k, n + 1 => pairCount k * partialHistories (k - 1) n

/-- The eight outcomes of coalescence on the three cherry stems. -/
def initialLeft (i : ℕ) : List ℕ :=
  (if i.testBit 0 then [3] else [1, 2]) ++
  (if i.testBit 1 then [12] else [4, 8])

def initialRight (i : ℕ) : List ℕ :=
  if i.testBit 2 then [48] else [16, 32]

/-- Conditional split probability given a cherry outcome and `n` mergers
on the four-taxon ancestral population. This is a ratio of exact counts. -/
def conditional (target i n : ℕ) : ℚ :=
  let p := initialLeft i
  let r := initialRight i
  (jumpCount n target p r false : ℚ) /
    (partialHistories p.length n * histories (p.length - n + r.length) : ℕ)

/-- The finite table of conditional history probabilities. -/
def conditionalVector (target : ℕ) : List ℚ :=
  (List.range 8).flatMap fun i => (List.range 4).map (conditional target i)

noncomputable section

/-- Pure-death transition probabilities for at most four lineages,
with `w = exp(-tw)`. Each pair coalesces at rate one. -/
def transition (k j : ℕ) (w : ℝ) : ℝ :=
  match k, j with
  | 1, 1 => 1
  | 2, 2 => w
  | 2, 1 => 1 - w
  | 3, 3 => w ^ 3
  | 3, 2 => (3 / 2 : ℝ) * (w - w ^ 3)
  | 3, 1 => 1 - (3 / 2 : ℝ) * w + (1 / 2 : ℝ) * w ^ 3
  | 4, 4 => w ^ 6
  | 4, 3 => 2 * (w ^ 3 - w ^ 6)
  | 4, 2 => (9 / 5 : ℝ) * w - 3 * w ^ 3 + (6 / 5 : ℝ) * w ^ 6
  | 4, 1 => 1 - (9 / 5 : ℝ) * w + w ^ 3 - (1 / 5 : ℝ) * w ^ 6
  | _, _ => 0

def cherryWeight (i : ℕ) (x y z : ℝ) : ℝ :=
  (if i.testBit 0 then 1 - x else x) *
  (if i.testBit 1 then 1 - y else y) *
  (if i.testBit 2 then 1 - z else z)

/-- The split marginal from the finite Kingman experiment. -/
def splitProbability (target : ℕ) (x y z w : ℝ) : ℝ :=
  ((List.range 8).map fun i =>
    cherryWeight i x y z *
      ((List.range (initialLeft i).length).map fun n =>
        transition (initialLeft i).length ((initialLeft i).length - n) w *
          ((conditionalVector target).getD (4 * i + n) 0 : ℝ)).sum).sum

/-- Scores for the three candidate root-adjacent cherries. -/
def scoreA (p : ℕ → ℝ) : ℝ := -p 3 - 2 * p 13 + 2 * p 20

def scoreB (p : ℕ → ℝ) : ℝ := -p 12 - 2 * p 7 + 2 * p 17

def scoreC (p : ℕ → ℝ) : ℝ := -p 48 - 2 * p 19 + 2 * p 5

/-- A symmetric, explicit lower bound for both winning score gaps. -/
def margin (x y z w : ℝ) : ℝ := (1 / 3 : ℝ) * w * z * (1 - w ^ 2) * (x + y)

/-- The nine split marginals used by the root classifier. `across i` is the
cross-pair split between the two cherries other than `i`. -/
structure SplitData where
  cherry : Fin 3 → ℝ
  triple : Fin 3 → ℝ
  across : Fin 3 → ℝ

def dataScore (p : SplitData) (i : Fin 3) : ℝ :=
  -p.cherry i - 2 * p.triple i + 2 * p.across i

/-- Actual split marginals for the canonical model whose root-adjacent cherry is 2. -/
def canonicalData (x y z w : ℝ) : SplitData where
  cherry i := if i = 0 then splitProbability 3 x y z w else
    if i = 1 then splitProbability 12 x y z w else splitProbability 48 x y z w
  triple i := if i = 0 then splitProbability 13 x y z w else
    if i = 1 then splitProbability 7 x y z w else splitProbability 19 x y z w
  across i := if i = 0 then splitProbability 20 x y z w else
    if i = 1 then splitProbability 17 x y z w else splitProbability 5 x y z w

/-- Cyclic relabelling taking the specified root-adjacent cherry to 2. -/
def rootPermutation (root i : Fin 3) : Fin 3 :=
  if root = 0 then (if i = 0 then 2 else if i = 1 then 0 else 1)
  else if root = 1 then (if i = 0 then 1 else if i = 1 then 2 else 0)
  else i

/-- All three rooted six-taxon models, obtained by cyclically relabelling the
three cherries in the canonical finite Kingman experiment. -/
def rootedData (root : Fin 3) (x y z w : ℝ) : SplitData where
  cherry i := (canonicalData x y z w).cherry (rootPermutation root i)
  triple i := (canonicalData x y z w).triple (rootPermutation root i)
  across i := (canonicalData x y z w).across (rootPermutation root i)

/-- The nine empirical coordinates have uniform error at most ε. -/
def CoordinateError (p q : SplitData) (ε : ℝ) : Prop :=
  ∀ i, |p.cherry i - q.cherry i| ≤ ε ∧
    |p.triple i - q.triple i| ≤ ε ∧ |p.across i - q.across i| ≤ ε

end

end SixTaxonRoot

/-! Independent statements. Definitions above are copied verbatim from Defs.lean. -/

namespace SixTaxonRootChallenge

open SixTaxonRoot

theorem score_gap_left (x y z w : ℝ) :
    scoreC (fun a => splitProbability a x y z w) -
      scoreA (fun a => splitProbability a x y z w) =
    w * z * (1 - w) / 45 *
      (15 * (w + 1) * (2 * x + y) -
        2 * x * y * (w ^ 4 + w ^ 3 + w ^ 2 + 3 * w + 3)) := by
  sorry

theorem score_gap_right (x y z w : ℝ) :
    scoreC (fun a => splitProbability a x y z w) -
      scoreB (fun a => splitProbability a x y z w) =
    w * z * (1 - w) / 45 *
      (15 * (w + 1) * (2 * y + x) -
        2 * y * x * (w ^ 4 + w ^ 3 + w ^ 2 + 3 * w + 3)) := by
  sorry

theorem root_score_unique (x y z w : ℝ)
    (hx : 0 < x) (hx1 : x ≤ 1) (hy : 0 < y) (hy1 : y ≤ 1)
    (hz : 0 < z) (hw : 0 < w) (hw1 : w < 1) :
    scoreA (fun a => splitProbability a x y z w) <
      scoreC (fun a => splitProbability a x y z w) ∧
    scoreB (fun a => splitProbability a x y z w) <
      scoreC (fun a => splitProbability a x y z w) := by
  sorry

theorem rooted_data_unique (root i : Fin 3) (x y z w : ℝ)
    (hx : 0 < x) (hx1 : x ≤ 1) (hy : 0 < y) (hy1 : y ≤ 1)
    (hz : 0 < z) (hw : 0 < w) (hw1 : w < 1) (hne : i ≠ root) :
    dataScore (rootedData root x y z w) i <
      dataScore (rootedData root x y z w) root := by
  sorry

theorem root_identifiable (root root' : Fin 3) (x y z w x' y' z' w' : ℝ)
    (hx : 0 < x) (hx1 : x ≤ 1) (hy : 0 < y) (hy1 : y ≤ 1)
    (hz : 0 < z) (hw : 0 < w) (hw1 : w < 1)
    (hx' : 0 < x') (hx1' : x' ≤ 1) (hy' : 0 < y') (hy1' : y' ≤ 1)
    (hz' : 0 < z') (hw' : 0 < w') (hw1' : w' < 1)
    (heq : rootedData root x y z w = rootedData root' x' y' z' w') :
    root = root' := by
  sorry

theorem root_score_margin (x y z w : ℝ)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (hz : 0 ≤ z) (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    margin x y z w ≤
      scoreC (fun a => splitProbability a x y z w) -
        scoreA (fun a => splitProbability a x y z w) ∧
    margin x y z w ≤
      scoreC (fun a => splitProbability a x y z w) -
        scoreB (fun a => splitProbability a x y z w) := by
  sorry

theorem central_root_tie (x y z : ℝ) :
    scoreA (fun a => splitProbability a x y z 1) =
      scoreC (fun a => splitProbability a x y z 1) ∧
    scoreB (fun a => splitProbability a x y z 1) =
      scoreC (fun a => splitProbability a x y z 1) := by
  sorry

theorem dataScore_lipschitz (p q : SplitData) (ε : ℝ)
    (h : CoordinateError p q ε) (i : Fin 3) :
    |dataScore p i - dataScore q i| ≤ 5 * ε := by
  sorry

theorem root_score_robust (root : Fin 3) (x y z w ε : ℝ) (q : SplitData)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (hz : 0 ≤ z) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hclose : CoordinateError (rootedData root x y z w) q ε)
    (hgap : 10 * ε < margin x y z w) :
    ∀ i : Fin 3, i ≠ root → dataScore q i < dataScore q root := by
  sorry

theorem empirical_winner_certified (p q : SplitData) (ε : ℝ) (winner : Fin 3)
    (hclose : CoordinateError p q ε)
    (hgap : ∀ i : Fin 3, i ≠ winner → 10 * ε < dataScore q winner - dataScore q i) :
    ∀ i : Fin 3, i ≠ winner → dataScore p i < dataScore p winner := by
  sorry

theorem margin_sharp_at_boundary (y z w : ℝ) :
    scoreC (fun a => splitProbability a 0 y z w) -
      scoreA (fun a => splitProbability a 0 y z w) = margin 0 y z w := by
  sorry

end SixTaxonRootChallenge
