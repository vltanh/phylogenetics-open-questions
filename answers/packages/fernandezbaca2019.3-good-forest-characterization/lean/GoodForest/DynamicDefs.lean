import GoodForest.Models

namespace GoodForest
open scoped BigOperators
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An actual acyclic spanning subgraph with exactly the original components. -/
def SpanningForest (G F : SimpleGraph V) : Prop :=
  F ≤ G ∧ F.IsAcyclic ∧ ∀ x y, G.Reachable x y → F.Reachable x y

def markedEdgeCost (S : Finset V) (w : V → ℕ) (e : Sym2 V) : ℕ :=
  ∑ v ∈ S, if v ∈ e then w v else 0

def forestCost (S : Finset V) (w : V → ℕ) (F : SimpleGraph V) : ℕ :=
  ∑ e ∈ F.edgeFinset, markedEdgeCost S w e

def internalCost (S : Finset V) (w : V → ℕ) (F : SimpleGraph V) : ℕ :=
  ∑ v ∈ internal S F, w v

/-- A copy choice on the actual edge set of a forest; false means cheap. -/
def CopyAllowed (marked : Sym2 V → Prop) (q : Sym2 V → Bool)
    (F : SimpleGraph V) : Prop :=
  ∀ e ∈ F.edgeFinset, marked e → q e = true

def copyCost (w : Sym2 V → ℕ) (q : Sym2 V → Bool) (F : SimpleGraph V) : ℕ :=
  ∑ e ∈ F.edgeFinset, if q e then w e else 0

def currentCost (marked : Sym2 V → Prop) (w : Sym2 V → ℕ)
    (F : SimpleGraph V) : ℕ :=
  ∑ e ∈ F.edgeFinset, if marked e then w e else 0

/-- The live-edge invariant at a top-down frontier: only the parent can be marked. -/
def ParentFrontier (G : SimpleGraph V) (S : Finset V) (parent : Sym2 V → V) : Prop :=
  ∀ e ∈ G.edgeFinset, parent e ∈ e ∧
    ∀ v ∈ S, v ∈ e → v = parent e

def cheapestCopy (marked : Sym2 V → Prop) (e : Sym2 V) : Bool :=
  decide (marked e)

/-- The edge labels retained by the purely decremental two-copy construction. -/
def liveCopies (alive marked : Finset (Sym2 V)) : Finset (Sym2 V × Bool) :=
  (alive.product {true}) ∪ ((alive \ marked).product {false})

end
end GoodForest
