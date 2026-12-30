module

public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Probability.Distributions.Poisson.Basic

/-! # Quartet positivity and the two-population matching bound

This file imports only Mathlib. Its concrete binary trees, probability laws and
consistency definitions are copied exactly from the project, without proof modules.
The main genealogy theorem assumes a family of actual finite labelled binary-tree
distributions. It does not assume positivity or the non-anomaly inequality.
The process statements cover explicit pair clocks, conditional parental routing,
finite clock histories and a Poisson mixture with a common capacity. Independence
from that capacity, full network-DAG execution and Dirichlet integration remain
outside the formal process correspondence. The main genealogy theorem continues
to take its family consistency hypothesis explicitly.
-/

@[expose] public section

noncomputable section

-- BEGIN COPIED DEFINITIONS
-- Exact definitions from RootBlob/Defs.lean
namespace RootBlob

open scoped BigOperators

variable {α : Type*}

/-- The symmetries and total resolution identity of a quartet kernel.  Repeated
samples use the natural clone convention: a repeated pair is resolved, whereas
three or four identical samples receive probability `1 / 3` for each resolution. -/
structure QuartetLaws (K : α → α → α → α → ℝ) : Prop where
  pair_left : ∀ a b c d, K a b c d = K b a c d
  pair_right : ∀ a b c d, K a b c d = K a b d c
  pair_swap : ∀ a b c d, K a b c d = K c d a b
  resolution : ∀ a b c d, K a b c d + K a c b d + K a d b c = 1

/-- Positivity of each two-leaf slice, proved from the concrete tree representation. -/
def KernelPSD [Fintype α] (K : α → α → α → α → ℝ) : Prop :=
  ∀ a b (w : α → ℝ), 0 ≤ ∑ c, ∑ d, w c * w d * K a b c d

/-- The four-linear quartet average. -/
def quartetForm [Fintype α] (K : α → α → α → α → ℝ)
    (f g h k : α → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ d, f a * g b * h c * k d * K a b c d

/-- A probability weight on a finite leaf set. -/
def IsProbability [Fintype α] (μ : α → ℝ) : Prop :=
  (∀ a, 0 ≤ μ a) ∧ ∑ a, μ a = 1

/-- `m` sampled lineages from each of two source populations. -/
abbrev Sample (m : ℕ) := Fin m ⊕ Fin m

/-- The empirical distribution on the first population's lineages. -/
def firstPopulation (m : ℕ) : Sample m → ℝ
  | Sum.inl _ => 1 / m
  | Sum.inr _ => 0

/-- The empirical distribution on the second population's lineages. -/
def secondPopulation (m : ℕ) : Sample m → ℝ
  | Sum.inl _ => 0
  | Sum.inr _ => 1 / m

/-- A family of quartet laws consistent under retaining two distinct samples from each source. -/
def PairConsistent (K : (m : ℕ) → Sample m → Sample m → Sample m → Sample m → ℝ)
    (q : ℝ) : Prop :=
  ∀ m, 2 ≤ m → ∀ i j k l : Fin m, i ≠ j → k ≠ l →
    K m (Sum.inl i) (Sum.inl j) (Sum.inr k) (Sum.inr l) = q

/-- Copies of a leaf make the matching pair a resolved cherry. -/
def CloneLaw {α : Type*} (K : α → α → α → α → ℝ) : Prop :=
  ∀ a c d, a ≠ c → a ≠ d → K a a c d = 1

variable {Ω : Type*} [Fintype Ω]

/-- Expected quartet kernel of a finite distribution on genealogies. -/
def mixtureKernel (p : Ω → ℝ) (K : Ω → α → α → α → α → ℝ)
    (a b c d : α) : ℝ := ∑ ω, p ω * K ω a b c d

end RootBlob

-- Exact definitions from RootBlob/TreeDefs.lean
namespace RootBlob

/-- A finite rooted binary genealogy. Leaves are slots, so labels cannot repeat. -/
inductive BinaryTree where
  | leaf
  | node (left right : BinaryTree)

namespace BinaryTree

def Leaves : BinaryTree → Type
  | .leaf => Unit
  | .node l r => Leaves l ⊕ Leaves r

instance leavesFintype : (T : BinaryTree) → Fintype (Leaves T)
  | .leaf => inferInstanceAs (Fintype Unit)
  | .node l r =>
    letI := leavesFintype l
    letI := leavesFintype r
    inferInstanceAs (Fintype (Leaves l ⊕ Leaves r))

instance leafLeavesUnique : Unique (Leaves .leaf) :=
  inferInstanceAs (Unique Unit)

/-- The rooted triple weight for the cherry `ab` against `c`.
Sampling the same leaf three times is resolved exchangeably. -/
def triple : (T : BinaryTree) → Leaves T → Leaves T → Leaves T → ℝ
  | .leaf, _, _, _ => 1/3
  | .node l _, .inl a, .inl b, .inl c => triple l a b c
  | .node _ r, .inr a, .inr b, .inr c => triple r a b c
  | .node _ _, .inl _, .inl _, .inr _ => 1
  | .node _ _, .inr _, .inr _, .inl _ => 1
  | .node _ _, .inl _, .inr _, _ => 0
  | .node _ _, .inr _, .inl _, _ => 0

/-- The unrooted quartet weight `ab|cd`, obtained by restricting the binary genealogy.
The 3-versus-1 root cases are rooted triples; the 2-versus-2 cases are resolved.
Four samples of the same leaf receive weight `1/3`. -/
def quartet : (T : BinaryTree) → Leaves T → Leaves T → Leaves T → Leaves T → ℝ
  | .leaf, _, _, _, _ => 1/3
  | .node l _, .inl a, .inl b, .inl c, .inl d => quartet l a b c d
  | .node _ r, .inr a, .inr b, .inr c, .inr d => quartet r a b c d
  | .node l _, .inl a, .inl b, .inl c, .inr _ => triple l a b c
  | .node l _, .inl a, .inl b, .inr _, .inl d => triple l a b d
  | .node l _, .inl a, .inr _, .inl c, .inl d => triple l c d a
  | .node l _, .inr _, .inl b, .inl c, .inl d => triple l c d b
  | .node _ r, .inr a, .inr b, .inr c, .inl _ => triple r a b c
  | .node _ r, .inr a, .inr b, .inl _, .inr d => triple r a b d
  | .node _ r, .inr a, .inl _, .inr c, .inr d => triple r c d a
  | .node _ r, .inl _, .inr b, .inr c, .inr d => triple r c d b
  | .node _ _, .inl _, .inl _, .inr _, .inr _ => 1
  | .node _ _, .inr _, .inr _, .inl _, .inl _ => 1
  | .node _ _, .inl _, .inr _, .inl _, .inr _ => 0
  | .node _ _, .inl _, .inr _, .inr _, .inl _ => 0
  | .node _ _, .inr _, .inl _, .inl _, .inr _ => 0
  | .node _ _, .inr _, .inl _, .inr _, .inl _ => 0

end BinaryTree
end RootBlob

-- Exact definitions from RootBlob/GenealogyDefs.lean
namespace RootBlob

open scoped BigOperators

/-- A finite probability distribution on concrete, bijectively labelled rooted
binary genealogies. Different outcomes may have different tree shapes. -/
structure GenealogyLaw (α : Type) where
  outcomeCount : ℕ
  weight : Fin outcomeCount → ℝ
  weight_nonneg : ∀ ω, 0 ≤ weight ω
  weight_sum : ∑ ω, weight ω = 1
  tree : Fin outcomeCount → BinaryTree
  label : ∀ ω, α ≃ (tree ω).Leaves

namespace GenealogyLaw

variable {α : Type}

/-- Quartet expectation, with the concrete tree's clone convention. -/
def kernel (G : GenealogyLaw α) (a b c d : α) : ℝ :=
  mixtureKernel G.weight
    (fun ω a b c d => (G.tree ω).quartet
      (G.label ω a) (G.label ω b) (G.label ω c) (G.label ω d)) a b c d

end GenealogyLaw

/-- Arbitrarily large finite samples from two source populations. -/
abbrev GenealogyFamily := (m : ℕ) → 2 ≤ m → GenealogyLaw (Sample m)

/-- The values at sample sizes below two are immaterial and are set to uniform. -/
def familyKernel (G : GenealogyFamily) (m : ℕ) :
    Sample m → Sample m → Sample m → Sample m → ℝ :=
  if hm : 2 ≤ m then (G m hm).kernel
  else fun _a _b _c _d => BinaryTree.quartet .leaf () () () ()

end RootBlob

-- Exact definitions from RootBlob/CoalescentDefs.lean
namespace RootBlob.Coalescent

/-- A lineage carries its complete binary genealogy on the sampled labels. -/
inductive Tree (α : Type) where
  | leaf (label : α)
  | join (left right : Tree α)
  deriving DecidableEq, Repr

/-- Delete empty children and suppress a unary root after sample restriction. -/
def joinPruned {α : Type} : Option (Tree α) → Option (Tree α) → Option (Tree α)
  | none, right => right
  | left, none => left
  | some left, some right => some (.join left right)

/-- Restrict the complete genealogy to the labels selected by `keep`. -/
def prune {α : Type} (keep : α → Bool) : Tree α → Option (Tree α)
  | .leaf a => if keep a then some (.leaf a) else none
  | .join left right => joinPruned (prune keep left) (prune keep right)

/-- Every choice of one list position, together with the remaining positions.
Identical values retain their multiplicities. -/
def picks {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (picks rest).map (fun q => (q.1, a :: q.2))

/-- Every unordered pair of distinct positions, with its remaining forest.
The first component precedes the second in the original list. -/
def pairPicks {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest =>
    (picks rest).map (fun q => (a, q.1, q.2)) ++
    (pairPicks rest).map (fun q => (q.1, q.2.1, a :: q.2.2))

def projectPick {α β : Type} (project : α → Option β) (q : α × List α) :
    Option (β × List β) :=
  (project q.1).map (fun a => (a, q.2.filterMap project))

/-- Retain a pair clock exactly when both ancestral lineages remain nonempty. -/
def projectPair {α β : Type} (project : α → Option β) (q : α × α × List α) :
    Option (β × β × List β) :=
  (project q.1).bind (fun a =>
    (project q.2.1).map (fun b => (a, b, q.2.2.filterMap project)))

def forestPrune {α : Type} (keep : α → Bool) (forest : List (Tree α)) :
    List (Tree α) := forest.filterMap (prune keep)

/-- One actual Kingman pair-coalescence event. -/
def mergePair {α : Type} (q : Tree α × Tree α × List (Tree α)) : List (Tree α) :=
  .join q.1 q.2.1 :: q.2.2

/-- Each unordered active pair has rate one. Integer test functions already
determine the finite transition-rate coefficients; real test functions are also allowed. -/
def generator {α R : Type} [Add R] [Sub R] [Zero R]
    (test : List (Tree α) → R) (forest : List (Tree α)) : R :=
  ((pairPicks forest).map (fun q => test (mergePair q) - test forest)).sum

end RootBlob.Coalescent

-- Exact definitions from RootBlob/CoalescentClockDefs.lean
namespace RootBlob.Coalescent

/-- All ordered pairs of distinct lineage positions. Both child orientations
occur once, so the induced genealogy law does not depend on forest order.
Unit rates here are twice the conventional Kingman pair rate. -/
def orderedPairs {α : Type} (xs : List α) : List (α × α × List α) :=
  (picks xs).flatMap (fun p => (picks p.2).map (fun q => (p.1, q.1, q.2)))

def choiceSum {α : Type} (score : α → List α → Int) (xs : List α) : Int :=
  ((picks xs).map (fun q => score q.1 q.2)).sum

/-- The symmetrized generator assigns rate one to each ordered pair. Equivalently,
each unordered pair has rate two and a fair choice of child orientation. -/
def orderedGenerator {α : Type} (test : List (Tree α) → Int)
    (forest : List (Tree α)) : Int :=
  ((orderedPairs forest).map (fun q => test (mergePair q) - test forest)).sum

/-- An unnormalized uniformization tick with `C` clock slots. When the number
of active ordered clocks is at most `C`, the remaining slots are self-loops. -/
def clockOperator {α : Type} (C : Nat) (test : List (Tree α) → Int)
    (forest : List (Tree α)) : Int :=
  (C : Int) * test forest + orderedGenerator test forest

/-- The exact unnormalized test expectation after a specified number of clock ticks. -/
def clockIterate {α : Type} (C : Nat) : Nat → (List (Tree α) → Int) →
    List (Tree α) → Int
  | 0, test => test
  | k + 1, test => clockOperator C (clockIterate C k test)

/-- A concrete finite list of equally weighted successor states. Every actual
ordered merger occupies one slot, and unused slots repeat the current state. -/
def clockStep {α : Type} (N : Nat) (forest : List (Tree α)) : List (List (Tree α)) :=
  (orderedPairs forest).map mergePair ++
    List.replicate (N * (N - 1) - (orderedPairs forest).length) forest

/-- Final forests from every equally weighted length-`k` clock history.
Multiplicity records how many clock histories give the same final forest. -/
def clockOutcomes {α : Type} (N : Nat) : Nat → List (Tree α) → List (List (Tree α))
  | 0, forest => [forest]
  | k + 1, forest => (clockStep N forest).flatMap (clockOutcomes N k)

end RootBlob.Coalescent

-- Exact definitions from RootBlob/ClockMixtureDefs.lean
namespace RootBlob.Coalescent

/-- A common upper bound `N` supplies this many ordered-pair clock slots. -/
def clockCapacity (N : Nat) : Nat := N * (N - 1)

/-- The exact event frequency among all length-`k` clock histories.
For a probability interpretation use `N ≥ 2` and at most `N` initial lineages. -/
def clockProbability {α : Type} (N k : Nat) (event : List (Tree α) → Bool)
    (forest : List (Tree α)) : ℝ :=
  ((clockOutcomes N k forest).countP event : ℝ) / (clockCapacity N : ℝ) ^ k

/-- Poisson weights with mean `N(N-1)t/2`. The factor `1/2` gives each
unordered lineage pair the conventional Kingman rate one. -/
def poissonClockWeight (N : Nat) (t : ℝ) (k : Nat) : ℝ :=
  Real.exp (-((clockCapacity N : ℝ) * t / 2)) *
    ((clockCapacity N : ℝ) * t / 2) ^ k / (k.factorial : ℝ)

/-- An explicit continuous-time event law, obtained by Poisson mixing the
finite padded-clock laws with one fixed capacity `N`. Its definition does not
identify the laws obtained from different capacities. -/
def poissonClockProbability {α : Type} (N : Nat) (t : ℝ)
    (event : List (Tree α) → Bool) (forest : List (Tree α)) : ℝ :=
  ∑' k, poissonClockWeight N t k * clockProbability N k event forest

end RootBlob.Coalescent

-- Exact definitions from RootBlob/RoutingDefs.lean
namespace RootBlob.Coalescent

open scoped BigOperators

/-- An actual finite probability vector, used both for parental probabilities
and for latent finite mixtures of such vectors. -/
structure ProbabilityVector (S : Type) [Fintype S] where
  weight : S → ℝ
  nonneg : ∀ s, 0 ≤ weight s
  mass : ∑ s, weight s = 1

/-- Conditional independent parental choices, retaining the entire genealogy
carried by each ancestral lineage. -/
def routingMean {P α : Type} [Fintype P] (p : ProbabilityVector P) :
    List (Tree α) → (List (P × Tree α) → ℝ) → ℝ
  | [], test => test []
  | tree :: rest, test =>
    ∑ parent, p.weight parent *
      routingMean p rest (fun routed => test ((parent, tree) :: routed))

def projectRouting {P α : Type} (keep : α → Bool) (routed : P × Tree α) :
    Option (P × Tree α) :=
  (prune keep routed.2).map (fun tree => (routed.1, tree))

def pruneRouting {P α : Type} (keep : α → Bool) (routed : List (P × Tree α)) :
    List (P × Tree α) := routed.filterMap (projectRouting keep)

/-- A latent parental-probability vector is drawn once, then used for every lineage. -/
def mixtureRoutingMean {H P α : Type} [Fintype H] [Fintype P]
    (latent : ProbabilityVector H) (parent : H → ProbabilityVector P)
    (forest : List (Tree α)) (test : List (P × Tree α) → ℝ) : ℝ :=
  ∑ h, latent.weight h * routingMean (parent h) forest test

end RootBlob.Coalescent
-- END COPIED DEFINITIONS

namespace RootBlobChallenge

open RootBlob
open scoped BigOperators

/-- Every two-leaf slice of the concrete finite-tree quartet kernel is positive. -/
theorem quartet_slice_positive (T : BinaryTree) (a b : T.Leaves) (w : T.Leaves → ℝ) :
    0 ≤ ∑ c, ∑ d, w c * w d * T.quartet a b c d := by
  sorry

/-- The exact energy identity behind the paired-sampling inequality. -/
theorem quartet_energy (T : BinaryTree) (μ ν : T.Leaves → ℝ)
    (hμ : ∑ a, μ a = 1) (hν : ∑ a, ν a = 1) :
    quartetForm T.quartet μ μ ν ν - 1 / 3 =
      quartetForm T.quartet μ μ (ν - μ) (ν - μ) := by
  sorry

/-- Two independent draws from each of two leaf distributions match at least one third. -/
theorem paired_sampling (T : BinaryTree) (μ ν : T.Leaves → ℝ)
    (hμ : IsProbability μ) (hν : IsProbability ν) :
    1 / 3 ≤ quartetForm T.quartet μ μ ν ν := by
  sorry

/-- Sampling-consistent concrete two-population genealogies have matching probability at least one third. -/
theorem two_population_matching_bound (G : GenealogyFamily) (q : ℝ)
    (hconsistent : PairConsistent (familyKernel G) q) : 1 / 3 ≤ q := by
  sorry

/-- Quantitative strengthening when pair coalescence below the shared structure is possible. -/
theorem genealogy_stem_bound (G : GenealogyFamily) (q s : ℝ)
    (hconsistent : PairConsistent (familyKernel G) q) (hs : 0 ≤ s) :
    1 - 2 * s / 3 ≤ (1 - s) + s * q := by
  sorry

/-- A positive chance of pre-boundary pair coalescence makes the one-third bound strict. -/
theorem genealogy_stem_strict (G : GenealogyFamily) (q s : ℝ)
    (hconsistent : PairConsistent (familyKernel G) q)
    (hs : 0 ≤ s) (hs1 : s < 1) : 1 / 3 < (1 - s) + s * q := by
  sorry

/-- Equal cross resolutions are no more probable than the matching resolution. -/
theorem matching_dominates_equal_alternatives (p r : ℝ)
    (hp : 1 / 3 ≤ p) (htotal : p + r + r = 1) : r ≤ p := by
  sorry

open RootBlob.Coalescent

/-- Paper theorem: concrete pair-clock restriction, including idempotence,
clock cardinality, retained-clock identification and the real generator identity. -/
theorem pair_clock_restriction {α : Type} (keep : α → Bool)
    (test : List (RootBlob.Coalescent.Tree α) → ℝ)
    (hperm : ∀ xs ys, xs.Perm ys → test xs = test ys)
    (forest : List (RootBlob.Coalescent.Tree α)) :
    forestPrune keep (forestPrune keep forest) = forestPrune keep forest ∧
    2 * (pairPicks forest).length = forest.length * (forest.length - 1) ∧
    (pairPicks forest).filterMap (projectPair (prune keep)) =
      pairPicks (forestPrune keep forest) ∧
    generator (fun xs => test (forestPrune keep xs)) forest =
      generator test (forestPrune keep forest) := by
  sorry

/-- Paper theorem: conditional routing for every real probability vector on a finite parent set. -/
theorem conditional_parental_routing {P α : Type} [Fintype P] (p : ProbabilityVector P)
    (keep : α → Bool) (forest : List (RootBlob.Coalescent.Tree α)) (test : List (P × RootBlob.Coalescent.Tree α) → ℝ) :
    routingMean p forest (fun routed => test (pruneRouting keep routed)) =
      routingMean p (forestPrune keep forest) test := by
  sorry

/-- The routing identity also holds after a finite mixture over a shared latent vector. -/
theorem finite_latent_parental_routing {H P α : Type} [Fintype H] [Fintype P]
    (latent : ProbabilityVector H) (parent : H → ProbabilityVector P)
    (keep : α → Bool) (forest : List (RootBlob.Coalescent.Tree α)) (test : List (P × RootBlob.Coalescent.Tree α) → ℝ) :
    mixtureRoutingMean latent parent forest (fun routed => test (pruneRouting keep routed)) =
      mixtureRoutingMean latent parent (forestPrune keep forest) test := by
  sorry

/-- Paper theorem: exact finite history counts and event restriction at one fixed capacity. -/
theorem finite_clock_histories {α : Type} (N k : Nat) (keep : α → Bool)
    (event : List (RootBlob.Coalescent.Tree α) → Bool)
    (hperm : ∀ xs ys, xs.Perm ys → event xs = event ys)
    (forest : List (RootBlob.Coalescent.Tree α)) (hforest : forest.length ≤ N) :
    (clockOutcomes N k forest).length = (N * (N - 1)) ^ k ∧
    (∀ next ∈ clockOutcomes N k forest, next.length ≤ N) ∧
    (clockOutcomes N k forest).countP (fun xs => event (forestPrune keep xs)) =
      (clockOutcomes N k (forestPrune keep forest)).countP event := by
  sorry

/-- Positive capacity normalizes the finite counts to event probabilities. -/
theorem finite_clock_probability_pruning {α : Type} (N k : Nat) (hN : 2 ≤ N)
    (keep : α → Bool) (event : List (RootBlob.Coalescent.Tree α) → Bool)
    (hperm : ∀ xs ys, xs.Perm ys → event xs = event ys)
    (forest : List (RootBlob.Coalescent.Tree α)) (hforest : forest.length ≤ N) :
    0 ≤ clockProbability N k event forest ∧ clockProbability N k event forest ≤ 1 ∧
    clockProbability N k (fun xs => event (forestPrune keep xs)) forest =
      clockProbability N k event (forestPrune keep forest) := by
  sorry

/-- The explicit Poisson weights at mean N(N-1)t/2 are nonnegative and normalized. -/
theorem poisson_clock_weights (N : Nat) (t : ℝ) (ht : 0 ≤ t) :
    (∀ k, 0 ≤ poissonClockWeight N t k) ∧ HasSum (poissonClockWeight N t) 1 := by
  sorry

/-- The normalized clock-history mixture converges and gives event values in [0,1]. -/
theorem poisson_clock_probability {α : Type} (N : Nat) (hN : 2 ≤ N)
    (t : ℝ) (ht : 0 ≤ t) (event : List (RootBlob.Coalescent.Tree α) → Bool)
    (forest : List (RootBlob.Coalescent.Tree α)) (hforest : forest.length ≤ N) :
    Summable (fun k => poissonClockWeight N t k * clockProbability N k event forest) ∧
    0 ≤ poissonClockProbability N t event forest ∧
    poissonClockProbability N t event forest ≤ 1 := by
  sorry

/-- Paper theorem: the explicit continuous-time mixture commutes with pruning,
with the identical admissible capacity N and time t on both sides. -/
theorem poisson_clock_pruning {α : Type} (N : Nat) (_hN : 2 ≤ N)
    (t : ℝ) (_ht : 0 ≤ t) (keep : α → Bool) (event : List (RootBlob.Coalescent.Tree α) → Bool)
    (hperm : ∀ xs ys, xs.Perm ys → event xs = event ys)
    (forest : List (RootBlob.Coalescent.Tree α)) (hforest : forest.length ≤ N) :
    poissonClockProbability N t (fun xs => event (forestPrune keep xs)) forest =
      poissonClockProbability N t event (forestPrune keep forest) := by
  sorry

end RootBlobChallenge
