module

public import Mathlib

@[expose] public section

namespace LoanCriteria

/-- The genetic parent of the root is the root itself. -/
structure Genetic (V : Type*) where
  root : V
  parent : V → V
  date : V → ℕ
  fixed : parent root = root
  earlier : ∀ x, x ≠ root → date (parent x) < date x

/-- Every branch of a grid crosses each intervening integer date. -/
structure Grid {V : Type*} (G : Genetic V) (h : ℕ) : Prop where
  last : ∀ x, G.date x ≤ h
  step : ∀ x, x ≠ G.root → G.date x = G.date (G.parent x) + 1
  grows : ∀ x, G.date x < h → ∃ y, y ≠ G.root ∧ G.parent y = x

/-- The extra order breaks ties among contemporaries within a single history. -/
def Resolution {V : Type*} (G : Genetic V) (q : V → V) : Prop :=
  q G.root = G.root ∧ ∃ phase : V → ℕ, ∀ x, q x ≠ G.parent x →
    G.date (q x) = G.date x ∧ phase (q x) < phase x

noncomputable section

open scoped Classical

def starts {V S : Type*} [Fintype V] (G : Genetic V) (q : V → V)
    (c : V → S) : Finset V :=
  Finset.univ.filter fun x => x = G.root ∨ c (q x) ≠ c x

def ConvexHistory {V S : Type*} [Fintype V] (G : Genetic V) (q : V → V)
    (c : V → S) : Prop :=
  Resolution G q ∧ Set.InjOn c (starts G q c : Set V)

/-- A transmitted state uses a lateral parent and agrees with that parent. -/
def transmissions {V S : Type*} [Fintype V] (G : Genetic V) (q : V → V)
    (c : V → S) : Finset V :=
  Finset.univ.filter fun x => q x ≠ G.parent x ∧ c (q x) = c x

def normalize {V S : Type*} (G : Genetic V) (q : V → V) (c : V → S)
    (x : V) : V :=
  if c (q x) = c x then q x else G.parent x

def Continues {V S : Type*} (G : Genetic V) (h : ℕ) (c : V → S) : Prop :=
  ∀ x, G.date x < h → ∃ y, G.parent y = x ∧ G.date y = G.date x + 1 ∧ c y = c x

def Extension {V S : Type*} (G : Genetic V) (h : ℕ) (tip c : V → S) : Prop :=
  ∀ x, G.date x = h → c x = tip x

/-- The root contributes one start. The second entry breaks parsimony ties. -/
def geneticKey {V S : Type*} [Fintype V] (G : Genetic V) (c : V → S) : ℕ ×ₗ ℕ :=
  toLex ((starts G G.parent c).card, ∑ x ∈ starts G G.parent c, G.date x)

def OptimalColor {V S : Type*} [Fintype V] (G : Genetic V) (h : ℕ)
    (tip c : V → S) : Prop :=
  Extension G h tip c ∧ ∀ d, Extension G h tip d → geneticKey G c ≤ geneticKey G d

end

end LoanCriteria
