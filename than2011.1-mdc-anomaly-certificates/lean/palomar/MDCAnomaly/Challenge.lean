-- BEGIN SHARED DEFINITIONS
import Mathlib

/-!
Finite rooted-tree coalescent definitions. Branch parameter q means exp(-t).
The root branch has q=0. No precomputed gene-tree probability table is used.
-/
namespace MDCAnomaly

inductive Tree where
  | leaf : ℕ → Tree
  | fork : Tree → Tree → Tree
  deriving DecidableEq, Repr, Inhabited

open Tree

/-- Bit-mask of the leaf labels. All applications below have distinct labels. -/
def mask : Tree → ℕ
  | leaf i => 2 ^ i
  | fork a b => mask a ||| mask b

def internalMasks : Tree → List ℕ
  | leaf _ => []
  | fork a b => mask (fork a b) :: (internalMasks a ++ internalMasks b)

/-- Maximal gene-tree subtrees whose leaf sets lie in the given species cluster. -/
def purePieces (g : Tree) (A : ℕ) : ℕ :=
  if mask g &&& A == mask g then 1 else
  match g with
  | leaf _ => 0
  | fork a b => purePieces a A + purePieces b A

/-- Including the root cluster adds zero, since it contains every gene-tree leaf. -/
def dcCost (g s : Tree) : ℕ :=
  ((internalMasks s).map fun A => purePieces g A - 1).sum

/-- All rooted nearest-neighbor interchanges, one edge at a time. -/
def nniMoves : Tree → List Tree
  | leaf _ => []
  | fork a b =>
      (nniMoves a).map (fun a' => fork a' b) ++
      (nniMoves b).map (fun b' => fork a b') ++
      (match a with
       | leaf _ => []
       | fork x y => [fork x (fork y b), fork y (fork x b)]) ++
      (match b with
       | leaf _ => []
       | fork x y => [fork (fork a x) y, fork (fork a y) x])

abbrev Forest := List Tree
abbrev ForestDist := List (Forest × ℚ)
abbrev GeneDist := List (Tree × ℚ)

/-- Each ordered merger chooses one unordered pair, at rate one. -/
def mergeChoices (f : Forest) : List Forest :=
  (List.range f.length).flatMap fun i =>
    ((List.range f.length).filter fun j => decide (i < j)).map fun j =>
      fork f[i]! f[j]! ::
        ((f.zipIdx).filter fun z => decide (z.2 ≠ i ∧ z.2 ≠ j)).map Prod.fst

def descendants : ℕ → Forest → List Forest
  | 0, f => [f]
  | r + 1, f => (mergeChoices f).flatMap (descendants r)

def rate (k : ℕ) : ℕ := k * (k - 1) / 2

/-- Probability of one specified merger sequence, followed by no further merger.
For 0 ≤ r < k the rates are distinct; this is the usual divided-difference
formula for a finite pure-death chain. q=0 is its infinite-time limit. -/
def sequenceWeight (k r : ℕ) (q : ℚ) : ℚ :=
  ((List.range (r + 1)).map fun i =>
    q ^ rate (k - i) /
      (((List.range (r + 1)).filter fun j => decide (j ≠ i)).map fun j =>
        (rate (k - j) : ℚ) - (rate (k - i) : ℚ)).prod).sum

def evolve (q : ℚ) (f : Forest) : ForestDist :=
  ((List.range f.length).flatMap fun r =>
    (descendants r f).map fun g => (g, sequenceWeight f.length r q)).filter
      (fun z => decide (z.2 ≠ 0))

/-- Species-node recursion. Duplicate states are retained and their weights add. -/
def forestDistribution (q : ℕ → ℚ) : Tree → ForestDist
  | leaf i => [([leaf i], 1)]
  | fork a b =>
      (forestDistribution q a).flatMap fun u =>
        (forestDistribution q b).flatMap fun v =>
          (evolve (q (mask (fork a b))) (u.1 ++ v.1)).map fun z =>
            (z.1, u.2 * v.2 * z.2)

def geneDistribution (q : ℕ → ℚ) (s : Tree) : GeneDist :=
  (forestDistribution q s).filterMap fun z =>
    match z.1 with
    | [g] => some (g, z.2)
    | _ => none

def meanCost (p : GeneDist) (s : Tree) : ℚ :=
  (p.map fun z => z.2 * (dcCost z.1 s : ℚ)).sum

def strictNniLocal (p : GeneDist) (s : Tree) : Prop :=
  (nniMoves s).all (fun t => decide (meanCost p s < meanCost p t)) = true

def reference : Tree := fork (fork (fork (leaf 1) (leaf 2))
  (fork (leaf 3) (leaf 4))) (leaf 0)

def rival : Tree := fork (fork (fork (leaf 1) (leaf 2)) (leaf 4))
  (fork (leaf 0) (leaf 3))

def branchParameters (A : ℕ) : ℚ :=
  if A = 6 then 7 / 10 else
  if A = 24 then 99 / 100 else
  if A = 30 then 9 / 10 else 0

def witnessDistribution : GeneDist := geneDistribution branchParameters reference

def gamma : ℚ := 651578183 / 60000000000

end MDCAnomaly
-- END SHARED DEFINITIONS

namespace MDCAnomalyChallenge
open MDCAnomaly

theorem five_taxon_trap :
    strictNniLocal witnessDistribution reference ∧
      meanCost witnessDistribution rival < meanCost witnessDistribution reference := by
  sorry

theorem quantitative_nni_margin :
    (nniMoves reference).all (fun t => decide
      (1668441817 / 60000000000 ≤
        meanCost witnessDistribution t - meanCost witnessDistribution reference)) = true := by
  sorry

theorem minimum_nni_margin_attained :
    (nniMoves reference).any (fun t => decide
      (meanCost witnessDistribution t - meanCost witnessDistribution reference =
        1668441817 / 60000000000)) = true := by
  sorry

theorem nonlocal_improvement :
    meanCost witnessDistribution reference - meanCost witnessDistribution rival = gamma := by
  sorry

theorem mixture_margin (a b M d g : ℝ)
    (ha : g ≤ a) (haM : a ≤ M) (hb : -M ≤ b)
    (hd : 0 ≤ d) (hmargin : 2 * M * d < g) :
    0 < (1 - d) * a + d * b := by
  sorry

theorem padding_error_identity (M K g : ℝ)
    (hM : 0 < M) (hK : 0 < K) :
    2 * M * (K * (g / (4 * M * K))) = g / 2 := by
  sorry

theorem padding_error_budget (M K g : ℝ)
    (hM : 0 < M) (hK : 0 < K) (hg : 0 < g) :
    0 < g / (4 * M * K) ∧
      2 * M * (K * (g / (4 * M * K))) < g := by
  sorry

end MDCAnomalyChallenge
