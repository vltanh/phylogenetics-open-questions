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
