module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Fold
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Push

@[expose] public section

/-! Branch parameters are survival probabilities. The ancestral population has survival zero. -/
namespace MDCAnomaly

inductive Tree where
  | leaf : ℕ → Tree
  | fork : Tree → Tree → Tree
  deriving DecidableEq, Repr, Inhabited

open MDCAnomaly.Tree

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
For 0 ≤ r < k the rates are distinct. Partial fractions give the finite
pure-death transition and q = 0 gives its infinite-time limit. -/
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

namespace MDCAnomaly
open MDCAnomaly.Tree

/-- Sum over all pairs that include the indicated lineage. -/
noncomputable def fixedPair (x : Tree) : Forest → (Forest → ℝ) → ℝ
  | [], _ => 0
  | y :: ys, F => F (fork x y :: ys) + fixedPair x ys (fun f => F (y :: f))

/-- Sum a continuation over unordered mergers. -/
noncomputable def pairSum : Forest → (Forest → ℝ) → ℝ
  | [], _ => 0
  | x :: xs, F => fixedPair x xs F + pairSum xs (fun f => F (x :: f))

noncomputable def paths : ℕ → Forest → (Forest → ℝ) → ℝ
  | 0, f, F => F f
  | n + 1, f, F => pairSum f (fun g => paths n g F)

noncomputable def mass (k r : ℕ) (q : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (r + 1), q ^ rate (k - i) /
    ∏ j ∈ (Finset.range (r + 1)).erase i, ((rate (k - j) : ℝ) - rate (k - i))

noncomputable def branch (q : ℝ) (f : Forest) (F : Forest → ℝ) : ℝ :=
  ∑ r ∈ Finset.range f.length, mass f.length r q * paths r f F

/-- Full-history weighted sum. At the root use survival zero. -/
noncomputable def walk (q : ℕ → ℝ) : Tree → (Forest → ℝ) → ℝ
  | leaf i, F => F [leaf i]
  | fork a b, F => walk q a fun f =>
      walk q b fun g => branch (q (mask (fork a b))) (f ++ g) F

/-- Pure lineages, other lineages, and maximal pure subtrees in other lineages. -/
abbrev State := ℕ × ℕ × ℕ

def pure (A : ℕ) (g : Tree) : Bool := mask g &&& A == mask g

def tag (A : ℕ) (g : Tree) : State :=
  if pure A g then (1, 0, 0) else (0, 1, purePieces g A)

def project (A : ℕ) (f : Forest) : State := (f.map (tag A)).sum

def advance (i j : Bool) (s : State) : State :=
  if i && j then (s.1 - 1, s.2.1, s.2.2)
  else if i || j then (s.1 - 1, s.2.1, s.2.2 + 1)
  else (s.1, s.2.1 - 1, s.2.2)

noncomputable def step (a b : ℕ) (s : State) (F : State → ℝ) : ℝ :=
  (a.choose 2 : ℝ) * F (advance true true s) +
    (a : ℝ) * b * F (advance true false s) +
    (b.choose 2 : ℝ) * F (advance false false s)

noncomputable def compressed : ℕ → State → (State → ℝ) → ℝ
  | 0, s, F => F s
  | n + 1, s, F => step s.1 s.2.1 s (fun t => compressed n t F)

noncomputable def pop (q : ℝ) (s : State) (F : State → ℝ) : ℝ :=
  ∑ r ∈ Finset.range (s.1 + s.2.1), mass (s.1 + s.2.1) r q * compressed r s F

noncomputable def flow (q : ℕ → ℝ) (A : ℕ) : Tree → (State → ℝ) → ℝ
  | leaf i, F => F (tag A (leaf i))
  | fork a b, F => flow q A a fun x =>
      flow q A b fun y => pop (q (mask (fork a b))) (x + y) F

def extra (A : ℕ) (f : Forest) : ℕ := (f.map (fun t => purePieces t A)).sum - 1

noncomputable def payoff (s : State) : ℝ := ((s.1 + s.2.2 - 1 : ℕ) : ℝ)

noncomputable def cladeWeight (q : ℕ → ℝ) (s : Tree) (A : ℕ) : ℝ :=
  flow q A s payoff

noncomputable def expected (q : ℕ → ℝ) (s t : Tree) : ℝ :=
  walk q s fun f => ((internalMasks t).map fun A => (extra A f : ℝ)).sum

noncomputable def score (w : ℕ → ℝ) : Tree → ℝ
  | leaf _ => 0
  | fork a b => w (mask (fork a b)) + (score w a + score w b)

end MDCAnomaly

namespace MDCAnomaly
open MDCAnomaly.Tree

def leaves : Tree → ℕ
  | leaf _ => 1
  | fork a b => leaves a + leaves b

/-- All internal survival parameters of this subtree are independent of x. -/
def fixed (q : ℝ → ℕ → ℝ) (t : Tree) : Prop :=
  ∀ i ∈ internalMasks t, ∀ x, q x i = q 0 i

/-- A single variable survival at a clade of at most m leaves. -/
def varying (m : ℕ) (q : ℝ → ℕ → ℝ) : Tree → Prop
  | leaf _ => False
  | fork a b =>
    ((∀ x, q x (mask (fork a b)) = x) ∧ leaves a + leaves b ≤ m ∧ fixed q a ∧ fixed q b) ∨
    ((∀ x, q x (mask (fork a b)) = q 0 (mask (fork a b))) ∧
      ((varying m q a ∧ fixed q b) ∨ (fixed q a ∧ varying m q b)))

def spectrum (m : ℕ) (F : ℝ → ℝ) : Prop :=
  ∃ c : ℕ → ℝ, ∀ x, F x = ∑ k ∈ Finset.range (m+1), c k * x ^ rate k

end MDCAnomaly

namespace MDCAnomaly
open MDCAnomaly.Tree
abbrev Cluster := Finset ℕ

def taxa : Tree → Cluster
  | leaf i => {i}
  | fork a b => taxa a ∪ taxa b

def valid : Tree → Prop
  | leaf _ => True
  | fork a b => valid a ∧ valid b ∧ Disjoint (taxa a) (taxa b)

def code (A : Cluster) : ℕ := A.fold (fun x y => x ||| y) 0 (fun i => 2 ^ i)

/-- Equality of labeled rooted topologies, allowing child exchanges. -/
def sameTopology : Tree → Tree → Prop
  | leaf i, leaf j => i = j
  | fork a b, fork x y =>
      (taxa a = taxa x ∧ sameTopology a x ∧ sameTopology b y) ∨
      (taxa a = taxa y ∧ sameTopology a y ∧ sameTopology b x)
  | _, _ => False

def cuts (A : Cluster) : Finset Cluster :=
  A.powerset.filter fun B => B ≠ ∅ ∧ B ≠ A

noncomputable def best (w : ℕ → ℝ) : ℕ → Cluster → ℝ
  | 0, _ => 0
  | n + 1, A =>
    if h : (cuts A).Nonempty then
      w (code A) + (cuts A).inf' h (fun B => best w n B + best w n (A \ B))
    else 0

def optimal (strict : Bool) (w : ℕ → ℝ) (t : Tree) : Prop :=
  ∀ u, valid u → taxa u = taxa t → score w t ≤ score w u ∧
    (strict = true → score w u = score w t → sameTopology t u)

/-- The Boolean selects ordinary or unique optimality. -/
def tests (strict : Bool) (w : ℕ → ℝ) : ℕ → Tree → Prop
  | _, leaf _ => True
  | n, fork a b =>
    tests strict w (n-1) a ∧ tests strict w (n-1) b ∧
    ∀ Y ∈ cuts (taxa (fork a b)),
      let u := best w (n-1) Y + best w (n-1) (taxa (fork a b) \ Y)
      score w a + score w b ≤ u ∧
        (strict = true → u = score w a + score w b → Y = taxa a ∨ Y = taxa b)

def survives (strict : Bool) (q : ℕ → ℝ) (s : Tree) : Prop :=
  ∀ t, valid t → taxa t = taxa s → expected q s s ≤ expected q s t ∧
    (strict = true → expected q s t = expected q s s → sameTopology s t)

end MDCAnomaly

namespace MDCAnomaly
open MDCAnomaly.Tree

/-- Polynomial expressions in the edge survivals with rational coefficients. -/
inductive polynomialMap : ((ℕ → ℝ) → ℝ) → Prop where
  | rat (a : ℚ) : polynomialMap (fun _ => (a : ℝ))
  | var (i : ℕ) : polynomialMap (fun q => q i)
  | plus {f g} : polynomialMap f → polynomialMap g → polynomialMap (fun q => f q + g q)
  | times {f g} : polynomialMap f → polynomialMap g → polynomialMap (fun q => f q * g q)

/-- Explicit enumeration for sign cells, with both child orders. -/
def candidates : ℕ → Cluster → Finset Tree
  | 0, _ => ∅
  | n+1, A =>
      if A.card = 1 then A.image leaf
      else (cuts A).biUnion fun B =>
        (candidates n B).biUnion fun a => (candidates n (A \ B)).image (fork a)

def pool (s : Tree) : Finset Tree := candidates (taxa s).card (taxa s)

noncomputable def contrast (s t : Tree) (q : ℕ → ℝ) : ℝ :=
  expected q s t - expected q s s

end MDCAnomaly

namespace MDCAnomaly

noncomputable def fiveParams (x y z : ℝ) (A : ℕ) : ℝ :=
  if A = 6 then x else if A = 24 then y else if A = 30 then z else 0

noncomputable def weight (x y z : ℝ) : ℕ → ℝ :=
  cladeWeight (fiveParams x y z) reference

noncomputable def gap (x y z : ℝ) (t : Tree) : ℝ :=
  expected (fiveParams x y z) reference t - expected (fiveParams x y z) reference reference

noncomputable def remote (x y z : ℝ) : ℝ :=
  (1080 - 360*z - y*(540+270*z+120*z^3) + x*(360-180*z-30*z^3) +
    x*y*(-150+108*z+40*z^3-19*z^6))/540

noncomputable def adjacent (x y z : ℝ) : ℝ :=
  (540 - 540*z - y*(90*z+120*z^3) + x*(360-270*z-90*z^3) +
    x*y*(60+108*z-20*z^3-19*z^6))/540

noncomputable def withinCore (x y z : ℝ) : ℝ :=
  (108 - 108*x + y*(72+12*z^3) + x*y*(-30+8*z^3+z^6))/108

def otherRival : Tree :=
  Tree.fork (Tree.fork (Tree.fork (Tree.leaf 3) (Tree.leaf 4)) (Tree.leaf 2))
    (Tree.fork (Tree.leaf 0) (Tree.leaf 1))

def firstMove : Tree :=
  Tree.fork (Tree.fork (Tree.fork (Tree.leaf 1) (Tree.leaf 2)) (Tree.leaf 0))
    (Tree.fork (Tree.leaf 3) (Tree.leaf 4))

def secondMove : Tree :=
  Tree.fork (Tree.fork (Tree.fork (Tree.leaf 3) (Tree.leaf 4)) (Tree.leaf 0))
    (Tree.fork (Tree.leaf 1) (Tree.leaf 2))

def interior (x y z : ℝ) : Prop :=
  0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧ 0 < z ∧ z < 1

noncomputable def closest (x y z : ℝ) : ℝ :=
  min (min (adjacent x y z) (adjacent y x z)) (min (remote x y z) (remote y x z))

def locallyStrict (x y z : ℝ) : Prop :=
  ∀ t ∈ nniMoves reference, 0 < gap x y z t

end MDCAnomaly

namespace MDCAnomaly
open MDCAnomaly.Tree

def core : Tree := fork (fork (leaf 1) (leaf 2)) (fork (leaf 3) (leaf 4))

def substBlock (K : Tree) : Tree → Tree
  | leaf i => if i = 0 then K else leaf i
  | fork a b => fork (substBlock K a) (substBlock K b)

def part (u : Tree) : Tree → Prop
  | leaf i => u = leaf i
  | fork a b => u = fork a b ∨ part u a ∨ part u b

def crosses (a b : Tree) : Prop :=
  (∃ i ∈ taxa a, i ∈ taxa b) ∧ (∃ j ∈ taxa a, j ∉ taxa b) ∧ (∃ k ∈ taxa b, k ∉ taxa a)

def good (g : Tree) : Prop := valid g ∧ taxa g = taxa reference

def block (K : Tree) : Prop := valid K ∧ Disjoint (taxa K) (taxa core)

def ideal (K : Tree) : GeneDist :=
  witnessDistribution.map fun z => (substBlock K z.1, z.2)

def eta : ℚ := 1668441817 / 60000000000

def comb : ℕ → Tree
  | 0 => leaf 5
  | k + 1 => fork (comb k) (leaf (k + 6))

noncomputable def mixed (K : Tree) (δ : ℝ) (bad : Tree → ℝ) (t : Tree) : ℝ :=
  (1-δ) * meanCost (ideal K) t + δ * bad t

noncomputable def bound (k : ℕ) : ℝ := (k+4:ℝ)*(k+3)/2

noncomputable def survival (k : ℕ) : ℝ := gamma / (4 * bound k * k)

noncomputable def failure (k : ℕ) : ℝ := 1 - (1 - survival k)^k

def boundedLaw (K : Tree) (k : ℕ) (bad : Tree → ℝ) : Prop :=
  ∀ t, leaves t = k+5 → taxa t = taxa (fork core K) → 0 ≤ bad t ∧ bad t ≤ bound k

end MDCAnomaly

open scoped BigOperators
open MDCAnomaly
open MDCAnomaly.Tree
noncomputable section
namespace MDCAnomalyChallenge

set_option linter.unusedSectionVars false
set_option warningAsError false

section

theorem project_payoff (A : ℕ) (f : Forest) :
    payoff (project A f) = extra A f := by
  sorry

theorem project_pair (A : ℕ) (f : Forest) (F : State → ℝ) :
    pairSum f (fun g => F (project A g)) =
      step (project A f).1 (project A f).2.1 (project A f) F := by
  sorry

theorem project_paths (A : ℕ) (r : ℕ) (f : Forest) (F : State → ℝ) :
    paths r f (fun g => F (project A g)) = compressed r (project A f) F := by
  sorry

theorem project_branch (A : ℕ) (q : ℝ) (f : Forest) (F : State → ℝ) :
    branch q f (fun g => F (project A g)) = pop q (project A f) F := by
  sorry

theorem project_walk (A : ℕ) (q : ℕ → ℝ) (s : Tree) (F : State → ℝ) :
    walk q s (fun g => F (project A g)) = flow q A s F := by
  sorry

theorem one_clade (A : ℕ) (q : ℕ → ℝ) (s : Tree) :
    walk q s (fun f => (extra A f : ℝ)) = cladeWeight q s A := by
  sorry

theorem walk_linear (q : ℕ → ℝ) (s : Tree) (a b : ℝ) (F G : Forest → ℝ) :
    walk q s (fun g => a * F g + b * G g) = a * walk q s F + b * walk q s G := by
  sorry

theorem singleton_cost (g t : Tree) :
    ((internalMasks t).map fun A => extra A [g]).sum = dcCost g t := by
  sorry

theorem expected_score (q : ℕ → ℝ) (s t : Tree) :
    expected q s t = score (cladeWeight q s) t := by
  sorry

theorem taxa_nonempty (t : Tree) : (taxa t).Nonempty := by
  sorry

theorem code_taxa (t : Tree) (ht : valid t) : code (taxa t) = mask t := by
  sorry

theorem cut_iff (A B : Cluster) :
    B ∈ cuts A ↔ B ⊂ A ∧ B.Nonempty := by
  sorry

theorem fork_sizes (a b : Tree) (h : valid (fork a b)) :
    (taxa a).card < (taxa (fork a b)).card ∧
    (taxa b).card < (taxa (fork a b)).card := by
  sorry

theorem fork_cut (a b : Tree) (h : valid (fork a b)) :
    taxa a ∈ cuts (taxa (fork a b)) ∧ taxa (fork a b) \ taxa a = taxa b := by
  sorry

theorem best_lower (w : ℕ → ℝ) (t : Tree) (ht : valid t)
    (n : ℕ) (hn : (taxa t).card ≤ n) :
    best w n (taxa t) ≤ score w t := by
  sorry

theorem best_attained (w : ℕ → ℝ) (n : ℕ) (A : Cluster)
    (ha : A.Nonempty) (hn : A.card ≤ n) :
    ∃ t, valid t ∧ taxa t = A ∧ score w t = best w n A := by
  sorry

theorem tests_iff (strict : Bool) (w : ℕ → ℝ) (t : Tree) (ht : valid t)
    (n : ℕ) (hn : (taxa t).card ≤ n) :
    tests strict w n t ↔ optimal strict w t := by
  sorry

theorem anomaly_test (strict : Bool) (q : ℕ → ℝ) (s : Tree) (hs : valid s) :
    survives strict q s ↔ tests strict (cladeWeight q s) (taxa s).card s := by
  sorry

theorem anomaly_iff (q : ℕ → ℝ) (s : Tree) :
    (∃ t, valid t ∧ taxa t = taxa s ∧ expected q s t < expected q s s) ↔
    best (cladeWeight q s) (taxa s).card (taxa s) < expected q s s := by
  sorry

theorem optimum_at (q : ℕ → ℝ) (s t : Tree) (ht : valid t) :
    (∀ u, valid u → taxa u = taxa t → expected q s t ≤ expected q s u) ↔
    expected q s t = best (cladeWeight q s) (taxa t).card (taxa t) := by
  sorry

theorem mass_polynomial (k r A : ℕ) : polynomialMap (fun q => mass k r (q A)) := by
  sorry

theorem walk_polynomial (s : Tree) (F : (ℕ → ℝ) → Forest → ℝ)
    (h : ∀ g, polynomialMap (fun q => F q g)) :
    polynomialMap (fun q => walk q s (F q)) := by
  sorry

theorem expected_polynomial (s t : Tree) : polynomialMap (fun q => expected q s t) := by
  sorry

theorem contrast_polynomial (s t : Tree) : polynomialMap (contrast s t) := by
  sorry

theorem candidate_iff (s t : Tree) : t ∈ pool s ↔ valid t ∧ taxa t = taxa s := by
  sorry

theorem sign_cells (s : Tree) (hs : valid s) (strict : Bool) :
    (∀ t ∈ pool s, polynomialMap (contrast s t)) ∧
    ∀ q, tests strict (cladeWeight q s) (taxa s).card s ↔
      ∀ t ∈ pool s, 0 ≤ contrast s t q ∧
        (strict = true → contrast s t q = 0 → sameTopology s t) := by
  sorry

theorem leaf_count (t : Tree) (ht : valid t) : leaves t = (taxa t).card := by
  sorry

theorem variable_branch (m : ℕ) (f : Forest) (F : Forest → ℝ) (h : f.length ≤ m) :
    spectrum m (fun x => branch x f F) := by
  sorry

theorem single_edge (m : ℕ) (q : ℝ → ℕ → ℝ) (s : Tree) (hs : varying m q s)
    (F : Forest → ℝ) : spectrum m (fun x => walk (q x) s F) := by
  sorry

theorem score_spectrum (m : ℕ) (q : ℝ → ℕ → ℝ) (s t : Tree) (hs : varying m q s) :
    spectrum m (fun x => expected (q x) s t - expected (q x) s s) := by
  sorry

theorem edge_crossings (m : ℕ) (hm : 0 < m) (q : ℝ → ℕ → ℝ) (s t : Tree)
    (hs : varying m q s) :
    (∀ x, expected (q x) s t = expected (q x) s s) ∨
    ∃ Z : Finset ℝ, Z.card ≤ m - 1 ∧
      ∀ x, x ∈ Z ↔ 0 < x ∧ expected (q x) s t = expected (q x) s s := by
  sorry

theorem critical_values (m : ℕ) (hm : 0 < m) (q : ℝ → ℕ → ℝ)
    (s : Tree) (hs : varying m q s) :
    ∃ Z : Finset ℝ, Z.card ≤ (pool s).card * (m-1) ∧
      ∀ t ∈ pool s, ∀ x, 0 < x → x ∉ Z →
        (contrast s t (q x) = 0 ↔ ∀ y, contrast s t (q y) = 0) := by
  sorry

theorem axis_cells (m : ℕ) (hm : 0 < m) (q : ℝ → ℕ → ℝ)
    (s : Tree) (hs : varying m q s) :
    ∃ Z : Finset ℝ, Z.card ≤ (pool s).card * (m-1) ∧
      ∀ a b, 0 < a → a ≤ b → (∀ x, a ≤ x → x ≤ b → x ∉ Z) →
        ∀ t ∈ pool s, (contrast s t (q a) < 0 ↔ contrast s t (q b) < 0) ∧
          (contrast s t (q a) = 0 ↔ contrast s t (q b) = 0) := by
  sorry

theorem cherry_interpolation (q : ℝ → ℕ → ℝ) (s t : Tree) (hs : varying 2 q s)
    (a b u : ℝ) :
    expected (q ((1-u)*a + u*b)) s t - expected (q ((1-u)*a + u*b)) s s =
      (1-u) * (expected (q a) s t - expected (q a) s s) +
        u * (expected (q b) s t - expected (q b) s s) := by
  sorry

theorem cherry_interval (strict : Bool) (q : ℝ → ℕ → ℝ) (s : Tree) (hs : varying 2 q s)
    (a b u : ℝ) (hu : 0 < u) (hv : u < 1)
    (ha : survives strict (q a) s) (hb : survives strict (q b) s) :
    survives strict (q ((1-u)*a + u*b)) s := by
  sorry

theorem five_gap_values (x y z : ℝ) :
    gap x y z firstMove = adjacent x y z ∧ gap x y z secondMove = adjacent y x z ∧
    gap x y z rival = remote x y z ∧ gap x y z otherRival = remote y x z := by
  sorry

theorem nni_gaps (x y z : ℝ) :
    (nniMoves reference).map (gap x y z) =
      [withinCore x y z, withinCore x y z, withinCore y x z, withinCore y x z,
       adjacent y x z, adjacent x y z] := by
  sorry

theorem five_local (x y z : ℝ) (h : interior x y z) :
    locallyStrict x y z ↔ 0 < min (adjacent x y z) (adjacent y x z) := by
  sorry

theorem five_alternatives (x y z : ℝ) (h : interior x y z) (t : Tree)
    (ht : valid t) (he : taxa t = taxa reference) :
    (sameTopology reference t ∧ gap x y z t = 0) ∨
      0 < gap x y z t ∨ closest x y z ≤ gap x y z t := by
  sorry

theorem five_optimum (x y z : ℝ) (h : interior x y z) :
    survives false (fiveParams x y z) reference ↔ 0 ≤ closest x y z := by
  sorry

theorem five_uniqueness (x y z : ℝ) (h : interior x y z) :
    survives true (fiveParams x y z) reference ↔ 0 < closest x y z := by
  sorry

theorem five_minimum (x y z : ℝ) (h : interior x y z) :
    best (weight x y z) 5 (taxa reference) =
      expected (fiveParams x y z) reference reference + min 0 (closest x y z) := by
  sorry

theorem closest_ordered (x y z : ℝ) (h : interior x y z) (hxy : x ≤ y) :
    closest x y z = min (adjacent x y z) (remote x y z) ∧
      min (adjacent x y z) (adjacent y x z) = adjacent x y z := by
  sorry

theorem invisible_region (x y z : ℝ) (h : interior x y z) (hxy : x ≤ y) :
    (locallyStrict x y z ∧
      (∃ t, valid t ∧ taxa t = taxa reference ∧ gap x y z t < 0)) ↔
    0 < adjacent x y z ∧ remote x y z < 0 := by
  sorry

theorem stem_thresholds (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) (hy : y < 1) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ b < 1 ∧
      min (adjacent x y a) (remote x y a) = 0 ∧ adjacent x y b = 0 ∧
      (a < b ↔ remote x y b < 0) ∧
      ∀ z, 0 < z → z < 1 →
        (survives false (fiveParams x y z) reference ↔ z ≤ a) ∧
        (survives true (fiveParams x y z) reference ↔ z < a) ∧
        (locallyStrict x y z ↔ z < b) := by
  sorry

theorem inward_cherries (x y z u v : ℝ) (h : interior x y z)
    (hx : x ≤ u) (hu : u ≤ v) (hv : v ≤ y) (hs : x < u ∨ v < y)
    (ho : survives false (fiveParams x y z) reference) :
    survives true (fiveParams u v z) reference := by
  sorry

theorem sharp_slice (y : ℝ) (hy : 7/10 ≤ y) (hy' : y < 1) :
    locallyStrict (7/10) y (9/10) ∧
      (survives false (fiveParams (7/10) y (9/10)) reference ↔
        y ≤ 2930970000/2980320551) ∧
      (survives true (fiveParams (7/10) y (9/10)) reference ↔
        y < 2930970000/2980320551) := by
  sorry

theorem rational_nni_gaps :
    (nniMoves reference).map (fun t =>
      meanCost witnessDistribution t - meanCost witnessDistribution reference) =
      [3554088319/4000000000, 3554088319/4000000000,
       4580384957/12000000000, 4580384957/12000000000,
       2917713939/20000000000, 1668441817/60000000000] := by
  sorry

theorem witness_scores :
    expected (fiveParams (7/10) (99/100) (9/10)) reference reference =
      (meanCost witnessDistribution reference : ℝ) ∧
    expected (fiveParams (7/10) (99/100) (9/10)) reference rival =
      (meanCost witnessDistribution rival : ℝ) := by
  sorry

theorem witness_nni_agreement :
    (nniMoves reference).map (gap (7/10) (99/100) (9/10)) =
      ((nniMoves reference).map (fun t =>
        meanCost witnessDistribution t - meanCost witnessDistribution reference)).map
        (fun v => (v : ℝ)) := by
  sorry

theorem witness_normalized :
    (witnessDistribution.map Prod.snd).sum = 1 := by
  sorry

theorem witness_nonnegative :
    witnessDistribution.all (fun z => decide (0 ≤ z.2)) = true := by
  sorry

theorem witness_support (z : Tree × ℚ) (hz : z ∈ witnessDistribution) : good z.1 := by
  sorry

theorem reference_cost :
    meanCost witnessDistribution reference = 77934128183 / 30000000000 := by
  sorry

theorem rival_cost :
    meanCost witnessDistribution rival = 155216678183 / 60000000000 := by
  sorry

theorem strict_nni_local :
    strictNniLocal witnessDistribution reference := by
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

theorem five_taxon_trap :
    strictNniLocal witnessDistribution reference ∧
      meanCost witnessDistribution rival < meanCost witnessDistribution reference := by
  sorry

theorem gamma_positive : (0 : ℚ) < gamma := by
  sorry

theorem gamma_below_local_margin :
    gamma < 1668441817 / 60000000000 ∧ gamma < 1 := by
  sorry

theorem profile_witness :
    closest (7/10) (99/100) (9/10) = -(gamma : ℝ) ∧
    min (adjacent (7/10) (99/100) (9/10)) (adjacent (99/100) (7/10) (9/10)) = (eta : ℝ) ∧
    gap (7/10) (99/100) (9/10) rival = -(gamma : ℝ) := by
  sorry

theorem global_witness :
    expected (fiveParams (7/10) (99/100) (9/10)) reference rival =
      best (weight (7/10) (99/100) (9/10)) 5 (taxa reference) := by
  sorry

theorem mask_bit (g : Tree) (i : ℕ) : (mask g).testBit i = true ↔ i ∈ taxa g := by
  sorry

theorem fits (g t : Tree) : (mask g &&& mask t == mask g) = true ↔ taxa g ⊆ taxa t := by
  sorry

theorem pieces_full (g t : Tree) (h : taxa g ⊆ taxa t) : purePieces g (mask t) = 1 := by
  sorry

theorem pieces_split (a b t : Tree) (h : ¬taxa (fork a b) ⊆ taxa t) :
    purePieces (fork a b) (mask t) = purePieces a (mask t) + purePieces b (mask t) := by
  sorry

theorem pieces_pos (g t : Tree) (i : ℕ) (hi : i ∈ taxa g) (hj : i ∈ taxa t) :
    0 < purePieces g (mask t) := by
  sorry

theorem pieces_disjoint (g t : Tree) (hd : Disjoint (taxa g) (taxa t)) :
    purePieces g (mask t) = 0 := by
  sorry

theorem dc_fork (g a b : Tree) :
    dcCost g (fork a b) =
      (purePieces g (mask (fork a b)) - 1) + (dcCost g a + dcCost g b) := by
  sorry

theorem part_taxa (s g : Tree) (h : part s g) : taxa s ⊆ taxa g := by
  sorry

theorem part_pieces (s g : Tree) (h : part s g) (hg : valid g) :
    purePieces g (mask s) = 1 := by
  sorry

theorem part_cost (s g : Tree) (h : part s g) (hg : valid g) : dcCost g s = 0 := by
  sorry

theorem crossing_cost (s t g : Tree) (hs : part s g)
    (ht : taxa t ⊆ taxa g) (hc : crosses s t) : 1 ≤ dcCost g t := by
  sorry

theorem substitution_membership (i : ℕ) (K g : Tree) :
    i ∈ taxa (substBlock K g) ↔
      (i ≠ 0 ∧ i ∈ taxa g) ∨ (0 ∈ taxa g ∧ i ∈ taxa K) := by
  sorry

theorem substitution_valid (K g : Tree) (hk : block K) (hg : valid g)
    (h : taxa g ⊆ taxa reference) : valid (substBlock K g) := by
  sorry

theorem substitution_subset (K a b : Tree) (hk : block K)
    (ha : taxa a ⊆ taxa reference) (hb : taxa b ⊆ taxa reference) :
    taxa (substBlock K a) ⊆ taxa (substBlock K b) ↔ taxa a ⊆ taxa b := by
  sorry

theorem block_occurs (K g : Tree) (h : 0 ∈ taxa g) : part K (substBlock K g) := by
  sorry

theorem substitution_pieces (K g t : Tree) (hk : block K)
    (hg : taxa g ⊆ taxa reference) (ht : taxa t ⊆ taxa reference) :
    purePieces (substBlock K g) (mask (substBlock K t)) = purePieces g (mask t) := by
  sorry

theorem substitution_cost (K g t : Tree) (hk : block K) (hg : good g)
    (ht : taxa t ⊆ taxa reference) :
    dcCost (substBlock K g) (substBlock K t) = dcCost g t := by
  sorry

theorem expanded_taxa (K g : Tree) (hg : good g) :
    taxa (substBlock K g) = taxa (fork core K) := by
  sorry

theorem ideal_score (K t : Tree) (hk : block K) (ht : taxa t ⊆ taxa reference) :
    meanCost (ideal K) (substBlock K t) = meanCost witnessDistribution t := by
  sorry

theorem rotation_crosses (x y b : Tree) (h : valid (fork (fork x y) b)) :
    crosses (fork x y) (fork x b) ∧ crosses (fork x y) (fork y b) := by
  sorry

theorem nni_crosses (s t : Tree) (hs : valid s) (he : t ∈ nniMoves s) :
    taxa t = taxa s ∧ ∃ a b, part a s ∧ part b t ∧ crosses a b := by
  sorry

theorem nni_leaves (s t : Tree) (ht : t ∈ nniMoves s) : leaves t = leaves s := by
  sorry

theorem expanded_move (K u : Tree) (hk : block K) (hu : u ∈ nniMoves (fork core K)) :
    (∃ t ∈ nniMoves reference, u = substBlock K t) ∨
      (∀ g, good g → dcCost (substBlock K g) (fork core K) + 1 ≤ dcCost (substBlock K g) u) := by
  sorry

theorem ideal_margins (K : Tree) (hk : block K) :
    meanCost (ideal K) (fork core K) - meanCost (ideal K) (substBlock K rival) = gamma ∧
      ∀ u ∈ nniMoves (fork core K),
        eta ≤ meanCost (ideal K) u - meanCost (ideal K) (fork core K) := by
  sorry

theorem pieces_bound (g t : Tree) (hg : valid g) :
    purePieces g (mask t) ≤ (taxa g ∩ taxa t).card := by
  sorry

theorem cost_bound (g s : Tree) (hg : valid g) (ht : taxa g ⊆ taxa s) :
    2 * dcCost g s ≤ (leaves s - 1) * (leaves s - 2) := by
  sorry

theorem bounded_residual (K : Tree) (k n : ℕ) (P : Fin n → ℝ) (G : Fin n → Tree)
    (hp : ∀ i, 0 ≤ P i) (hn : ∑ i, P i = 1)
    (hg : ∀ i, valid (G i) ∧ taxa (G i) = taxa (fork core K)) :
    boundedLaw K k (fun t => ∑ i, P i * dcCost (G i) t) := by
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

theorem survival_budget (k : ℕ) (hk : 0 < k) :
    0 < survival k ∧ survival k < 1 ∧ 0 ≤ failure k ∧ failure k ≤ 1 ∧
      failure k ≤ k * survival k ∧ 2 * bound k * failure k ≤ (gamma : ℝ) / 2 := by
  sorry

theorem comb_block (k : ℕ) : block (comb k) ∧ leaves (comb k) = k + 1 := by
  sorry

theorem block_persistence (K : Tree) (k : ℕ) (hk : 0 < k) (hv : block K)
    (hn : leaves K = k+1) (bad : Tree → ℝ) (hb : boundedLaw K k bad) :
    let F := mixed K (failure k) bad
    (gamma : ℝ)/2 ≤ F (fork core K) - F (substBlock K rival) ∧
      ∀ t ∈ nniMoves (fork core K), (gamma : ℝ)/2 ≤ F t - F (fork core K) := by
  sorry

theorem every_size (k : ℕ) (hk : 0 < k) :
    ∃ K, block K ∧ leaves (fork core K) = k+5 ∧
      ∀ bad, boundedLaw K k bad →
        let F := mixed K (failure k) bad
        F (substBlock K rival) < F (fork core K) ∧
          ∀ t ∈ nniMoves (fork core K), F (fork core K) < F t := by
  sorry

end

end MDCAnomalyChallenge
