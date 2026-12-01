import Mathlib

/-! Canonical finite-model definitions. The species topology is a star of
two-tip clades plus singleton anchors. It is not an arbitrary binary species
tree. Root survival is a counted first-step Kingman recursion. -/
namespace CladeLengths
open Finset
noncomputable section

def rootPairs (n : ℕ) : Finset (Fin (n + 3) × Fin (n + 3)) := univ.offDiag

def rootSafePairs (n : ℕ) : Finset (Fin (n + 3) × Fin (n + 3)) :=
  (univ.erase (0 : Fin (n + 3))).offDiag

def safeRatio (n : ℕ) : ℝ := (rootSafePairs n).card / (rootPairs n).card

/-- n+2 root lineages, one distinguished singleton. Survival means that it
avoids every merger until all other lineages have merged to one. -/
def rootSurvival : ℕ → ℝ
  | 0 => 1
  | n + 1 => safeRatio n * rootSurvival n

def splitCount {ι : Type*} [Fintype ι] (b : ι → Bool) : ℕ :=
  (univ.filter fun i => b i = true).card

abbrev StarTaxon (ι : Type*) (s : ℕ) := (ι × Bool) ⊕ Fin s

/-- Root lineage i has one block if its cherry merged below the root,
and two singleton blocks otherwise; anchors always contribute one each. -/
abbrev RootLineage {ι : Type*} (b : ι → Bool) (s : ℕ) :=
  (Σ i : ι, Fin (if b i then 2 else 1)) ⊕ Fin s

def cherryBlock {ι : Type*} [DecidableEq ι] (s : ℕ) (i : ι) : Finset (StarTaxon ι s) :=
  {Sum.inl (i, false), Sum.inl (i, true)}

def cladeCompatible {α : Type*} [DecidableEq α] (A B : Finset α) : Prop :=
  A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

def rootWeight {ι : Type*} [Fintype ι] (s : ℕ) (b : ι → Bool) : ℝ :=
  rootSurvival (Fintype.card ι + s + splitCount b - 2)

def bernoulli {ι : Type*} [Fintype ι] (x : ι → ℝ) (b : ι → Bool) : ℝ :=
  ∏ i, if b i then x i else 1 - x i

def moment {ι : Type*} [Fintype ι] [DecidableEq ι] (p : (ι → Bool) → ℝ) (i : ι) : ℝ :=
  ∑ b, if b i then p b else 0

def weightedNormalizer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : (ι → Bool) → ℝ) (x : ι → ℝ) : ℝ := ∑ b, w b * bernoulli x b

def weightedMean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : (ι → Bool) → ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  (∑ b, if b i then w b * bernoulli x b else 0) / weightedNormalizer w x

/-- Raw complement-clade probability; x_i is the chance that cherry i
enters the root as two lineages. -/
def rawDeletion {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ℕ) (x : ι → ℝ) (i : ι) : ℝ :=
  ∑ b, if b i then rootWeight s b * bernoulli x b else 0

def subsetDeletion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ℕ) (I : Finset ι) (x : ι → ℝ) : ℝ := ∑ i ∈ I, rawDeletion s x i

/-- Vertex value whose Bernoulli extension is the subset sum. -/
def subsetVertex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ℕ) (I : Finset ι) (b : ι → Bool) : ℝ :=
  ((I.filter fun i => b i = true).card : ℝ) * rootWeight s b

def kingmanWeight (k : ℝ) : ℝ := 2 / (k * (k - 1))

def recoveryConstant (r s : ℕ) : ℝ :=
  2 * (s : ℝ) / ((2 * (r : ℝ) + s) * (2 * (r : ℝ) + s - 1) *
    (2 * (r : ℝ) + s - 2))

def fillConfig {ι : Type*} [DecidableEq ι] (j : ι)
    (c : {i : ι // i ≠ j} → Bool) (v : Bool) : ι → Bool :=
  fun i => if h : i = j then v else c ⟨i, h⟩

def coordinateMix {ι : Type*} [DecidableEq ι] (S : Finset ι) (x y : ι → ℝ) : ι → ℝ :=
  fun i => if i ∈ S then x i else y i

def IncreasingSubsetSlope {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ι → ℝ) (c : ℝ) : Prop :=
  ∀ (I : Finset ι) (j : ι) (z : ι → ℝ),
    (∀ k, 0 ≤ z k ∧ z k ≤ 1) →
    ∀ (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ 1 → j ∈ I →
      c * (b - a) ≤
        (∑ i ∈ I, f (Function.update z j b) i) -
        (∑ i ∈ I, f (Function.update z j a) i)

def DecreasingComplementSlope {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ι → ℝ) : Prop :=
  ∀ (I : Finset ι) (j : ι) (z : ι → ℝ),
    (∀ k, 0 ≤ z k ∧ z k ≤ 1) →
    ∀ (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ 1 → j ∉ I →
      (∑ i ∈ I, f (Function.update z j b) i) ≤
        (∑ i ∈ I, f (Function.update z j a) i)

end

end CladeLengths
