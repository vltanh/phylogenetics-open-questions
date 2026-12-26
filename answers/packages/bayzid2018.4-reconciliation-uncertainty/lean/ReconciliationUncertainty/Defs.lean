module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace ReconciliationUncertainty

inductive Tree (α : Type)
  | leaf : α → Tree α
  | node : Tree α → Tree α → Tree α
  deriving DecidableEq

open ReconciliationUncertainty.Tree

def leaves {α : Type} : Tree α → List α
  | leaf x => [x]
  | node a b => leaves a ++ leaves b

def support {α : Type} [DecidableEq α] (t : Tree α) : Finset α := (leaves t).toFinset

def localSplits {α : Type} [DecidableEq α] : Tree α → List (Finset α × Finset α)
  | leaf _ => []
  | node a b => (support a, support b) :: localSplits a ++ localSplits b

def project {α β : Type} (σ : α → β) : Tree α → Tree β
  | leaf x => leaf (σ x)
  | node a b => node (project σ a) (project σ b)

def clades {α : Type} [DecidableEq α] (t : Tree α) : List (Finset α) :=
  ((leaves t).map fun x => {x}) ++ (localSplits t).map (fun p => p.1 ∪ p.2)

noncomputable def ancestorPath {α : Type} [DecidableEq α]
    (C : Finset α) : Tree α → List (Finset α)
  | leaf x => [{x}]
  | node a b =>
    (support a ∪ support b) ::
      if C ⊆ support a then ancestorPath C a
      else if C ⊆ support b then ancestorPath C b
      else []

noncomputable def mapping {α : Type} [DecidableEq α] (S : Tree α)
    (C : Finset α) : Finset α := (ancestorPath C S).getLastD ∅

noncomputable def mappedDepth {α : Type} [DecidableEq α] (S : Tree α)
    (C : Finset α) : ℕ := (ancestorPath C S).length - 1

noncomputable def localDup {α : Type} [DecidableEq α] (S : Tree α) (a b : Finset α) : Bool :=
  decide (mapping S (a ∪ b) = mapping S a ∨ mapping S (a ∪ b) = mapping S b)

noncomputable def localLoss {α : Type} [DecidableEq α]
    (S : Tree α) (a b : Finset α) : ℕ :=
  mappedDepth S a + mappedDepth S b - (2 * mappedDepth S (a ∪ b) +
    if localDup S a b then 0 else 2)

noncomputable def directCost {α : Type} [DecidableEq α] (S G : Tree α)
    (stem : Bool) (d l : ℝ) : ℝ :=
  ((localSplits G).map
    (fun p => d * (if localDup S p.1 p.2 then 1 else 0) + l * (localLoss S p.1 p.2 : ℝ))).sum
    + if stem then l * (mappedDepth S (support G) : ℝ) else 0

abbrev Law (α : Type) := List (ℝ × Tree α)

noncomputable def avg {α : Type} (P : Law α) (cost : Tree α → ℝ) : ℝ :=
  (P.map fun p => p.1 * cost p.2).sum

def validCopies {α β : Type} [DecidableEq β] (S : Tree β) (P : Law α) (σ : α → β) : Prop :=
  (leaves S).Nodup ∧ ∀ p ∈ P, (leaves p.2).Nodup ∧ support (project σ p.2) ⊆ support S

noncomputable def internalWithin {α : Type} [DecidableEq α]
    (P : Law α) (B : Finset α) : ℝ :=
  avg P (fun G => ((localSplits G).filter (fun p => decide (p.1 ∪ p.2 ⊆ B))).length)

noncomputable def leavesWithin {α : Type} [DecidableEq α]
    (P : Law α) (B : Finset α) : ℝ :=
  avg P (fun G => ((leaves G).filter (fun x => decide (x ∈ B))).length)

noncomputable def rootWithin {α : Type} [DecidableEq α] (P : Law α) (B : Finset α) : ℝ :=
  avg P (fun G => if support G ⊆ B then 1 else 0)

noncomputable def exposure {α : Type} [DecidableEq α] (P : Law α) (stem : Bool)
    (B : Finset α) : ℝ :=
  leavesWithin P B - internalWithin P B - (if stem then 0 else rootWithin P B)

noncomputable def speciations {α : Type} [DecidableEq α] (P : Law α) (X Y : Finset α) : ℝ :=
  avg P (fun G => ((localSplits G).filter (fun p =>
    decide ((p.1 ⊆ X ∧ p.2 ⊆ Y) ∨ (p.2 ⊆ X ∧ p.1 ⊆ Y)))).length)

noncomputable def directCrossings {α : Type} [DecidableEq α]
    (G : Tree α) (X : Finset α) (stem : Bool) : ℝ :=
  ((localSplits G).map fun p => if p.1 ∪ p.2 ⊆ X then 0 else
    (if p.1 ⊆ X then (1 : ℝ) else 0) + (if p.2 ⊆ X then 1 else 0)).sum +
      if stem = true ∧ support G ⊆ X then 1 else 0

noncomputable def directSpecAt {α : Type} [DecidableEq α]
    (S G : Tree α) (X : Finset α) : ℕ := by
  classical
  exact ((localSplits G).filter (fun p =>
    decide (mapping S (p.1 ∪ p.2) = X ∧ localDup S p.1 p.2 = false))).length

noncomputable def directDupAt {α : Type} [DecidableEq α]
    (S G : Tree α) (X : Finset α) : ℕ := by
  classical
  exact ((localSplits G).filter (fun p =>
    decide (mapping S (p.1 ∪ p.2) = X ∧ localDup S p.1 p.2 = true))).length

noncomputable def expectedCost {α : Type} [DecidableEq α] (P : Law α) (stem : Bool)
    (d l : ℝ) (S : Tree α) : ℝ :=
  d * internalWithin P (support S) +
    ((localSplits S).map fun p => l * (exposure P stem p.1 + exposure P stem p.2)
      - (d + 2*l) * speciations P p.1 p.2).sum

abbrev unorderedMatch {α : Type} [DecidableEq α]
    (A B : Finset α) (p : Finset α × Finset α) : Prop :=
  p = (A, B) ∨ p = (B, A)

noncomputable def splitMass {α : Type} [DecidableEq α]
    (P : Law α) (A B : Finset α) : ℝ :=
  avg P (fun G => ((localSplits G).filter (fun p => decide (unorderedMatch A B p))).length)

noncomputable def cladeMass {α : Type} [DecidableEq α] (P : Law α) (C : Finset α) : ℝ :=
  avg P (fun G => if C ∈ clades G then 1 else 0)

noncomputable def branchProbability {α : Type} [DecidableEq α] (P : Law α) (A B : Finset α) : ℝ :=
  splitMass P A B / cladeMass P (A ∪ B)

noncomputable def cladeFlow {α : Type} [Fintype α] [DecidableEq α] (P : Law α) :
    ℕ → Finset α → ℝ
  | 0, C => if C = Finset.univ then 1 else 0
  | fuel + 1, C =>
    if C = Finset.univ then 1 else
      ∑ D : Finset α, if C ⊂ D then
        cladeFlow P fuel D * branchProbability P C (D \ C)
      else 0

noncomputable def orthology {α β : Type} [DecidableEq α] [DecidableEq β]
    (σ : α → β) (S : Tree β) (P : Law α) (x y : α) : ℝ := by
  classical
  exact avg P (fun G => if ∃ p ∈ localSplits G,
    ((x ∈ p.1 ∧ y ∈ p.2) ∨ (x ∈ p.2 ∧ y ∈ p.1)) ∧
      localDup S (p.1.image σ) (p.2.image σ) = false
    then 1 else 0)

def admissible {α : Type} [DecidableEq α] (allow : Finset α → Finset α → Prop)
    (C : Finset α) (T : Tree α) : Prop :=
  support T = C ∧ (leaves T).Nodup ∧ ∀ p ∈ localSplits T, allow p.1 p.2

noncomputable def splitWeight {α : Type} [DecidableEq α] (P : Law α) (stem : Bool)
    (d l : ℝ) (A B : Finset α) : ℝ :=
  l * (exposure P stem A + exposure P stem B) - (d+2*l) * speciations P A B

def lift₂ (a b : Tree (Fin 6)) : Tree (Fin 6) := node a b

def a₀ : Tree (Fin 6) := node (node (leaf 0) (leaf 1)) (leaf 2)
def a₁ : Tree (Fin 6) := node (node (leaf 0) (leaf 2)) (leaf 1)
def b₀ : Tree (Fin 6) := node (node (leaf 3) (leaf 4)) (leaf 5)
def b₁ : Tree (Fin 6) := node (node (leaf 3) (leaf 5)) (leaf 4)
def host : Tree (Fin 6) := lift₂ a₀ b₀

noncomputable def correlated : Law (Fin 6) := [(1/2, lift₂ a₀ b₀), (1/2, lift₂ a₁ b₁)]
noncomputable def anticorrelated : Law (Fin 6) := [(1/2, lift₂ a₀ b₁), (1/2, lift₂ a₁ b₀)]
noncomputable def independent : Law (Fin 6) :=
  [(1/4, lift₂ a₀ b₀), (1/4, lift₂ a₀ b₁), (1/4, lift₂ a₁ b₀), (1/4, lift₂ a₁ b₁)]

noncomputable def variance (P : Law (Fin 6)) : ℝ :=
  avg P (fun G => (directCost host G false 1 1 - avg P (fun H => directCost host H false 1 1))^2)

end ReconciliationUncertainty
