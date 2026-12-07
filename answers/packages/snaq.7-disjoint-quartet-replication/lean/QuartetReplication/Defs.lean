module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace QuartetReplication

noncomputable def energy {Ω : Type*} [finiteΩ : Fintype Ω] (p x : Ω → ℝ) : ℝ :=
  ∑ ω, p ω * (x ω) ^ 2

noncomputable def mean {Ω : Type*} [finiteΩ : Fintype Ω] (p x : Ω → ℝ) : ℝ :=
  ∑ ω, p ω * x ω

noncomputable def totalWeight {I : Type*} [finiteI : Fintype I] (w : I → ℝ) : ℝ :=
  ∑ i, w i

noncomputable def weightSquares {I : Type*} [finiteI : Fintype I] (w : I → ℝ) : ℝ :=
  ∑ i, (w i) ^ 2

noncomputable def weightedScore {I Ω : Type*} [finiteI : Fintype I]
    (w : I → ℝ) (x : I → Ω → ℝ) (ω : Ω) : ℝ := ∑ i, w i * x i ω

noncomputable def mixtureMass {K Ω : Type*} (r : ℝ) (p : K → ℝ) (q : Ω → ℝ) :
    Sum K Ω → ℝ
  | .inl k => r * p k
  | .inr ω => (1 - r) * q ω

def mixtureScore {I K Ω : Type*} (f : K → ℝ) (x : I → Ω → ℝ) (i : I) :
    Sum K Ω → ℝ
  | .inl k => f k
  | .inr ω => x i ω

/-- The exponential moment contributed by holding times at 3,...,n+2 lineages. -/
noncomputable def kingmanMGF : ℕ → ℝ
  | 0 => 1
  | n + 1 => kingmanMGF n *
      (((n : ℝ) + 3) * ((n : ℝ) + 2) / (((n : ℝ) + 1) * ((n : ℝ) + 4)))

noncomputable def stemSuccess (b : Fin 4 → ℝ) : ℝ := ∏ i, (1 - b i)

def quartet (m : ℕ) (j : Fin m) : Finset (Fin 4 × Fin m) :=
  Finset.univ ×ˢ {j}

inductive BTree (α : Type*) where
  | leaf : α → BTree α
  | branch : BTree α → BTree α → BTree α
deriving DecidableEq

def BTree.map {α β : Type*} (f : α → β) : BTree α → BTree β
  | .leaf a => .leaf (f a)
  | .branch l r => .branch (l.map f) (r.map f)

def BTree.graft {α β : Type*} (g : α → BTree β) : BTree α → BTree β
  | .leaf a => g a
  | .branch l r => .branch (l.graft g) (r.graft g)

def joinTrees {α : Type*} : Option (BTree α) → Option (BTree α) → Option (BTree α)
  | none, r => r
  | l, none => l
  | some l, some r => some (.branch l r)

def BTree.prune {α : Type*} (keep : α → Bool) : BTree α → Option (BTree α)
  | .leaf a => if keep a then some (.leaf a) else none
  | .branch l r => joinTrees (l.prune keep) (r.prune keep)

end QuartetReplication
