module

public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators

/-! # Quartet positivity and the two-population matching bound

This file imports only Mathlib. Its concrete binary trees, probability laws and
consistency definitions are copied exactly from the project, without proof modules.
The main genealogy theorem assumes a family of actual finite labelled binary-tree
distributions. It does not assume positivity or the non-anomaly inequality.
The NMSC interpretation uses the sampling-consistency correspondence documented
in the accompanying paper; a separate continuous-time DAG simulator is outside scope.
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

end RootBlobChallenge
