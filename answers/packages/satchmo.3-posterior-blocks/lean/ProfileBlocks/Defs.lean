import Mathlib

open scoped BigOperators

namespace ProfileBlocks

variable {V : Type*}

/-- A finite ambient enumeration of strictly ordered vertex lists. Zero edge weights
allow the complete ordered graph to represent missing arcs. -/
structure RouteModel (V : Type*) where
  rank : V → ℕ
  edge : V → V → ℝ
  nonnegative : ∀ u v, 0 ≤ edge u v
  walks : Finset (List V)
  complete : ∀ p, p.Pairwise (fun u v => rank u < rank v) → p ∈ walks

/-- Multiply the weights of successive arcs, with value one on singleton paths. -/
def walkWeight (edge : V → V → ℝ) : List V → ℝ
  | [] => 1
  | u :: rest => (rest.head?.map (edge u)).getD 1 * walkWeight edge rest

/-- The finite sum over routes with prescribed endpoints and an extra condition. -/
noncomputable def routeSum (G : RouteModel V) (s t : V) (P : List V → Prop) : ℝ := by
  classical
  exact ∑ path ∈ G.walks,
    if path.head? = some s ∧ path.getLast? = some t ∧
        path.Pairwise (fun u v => G.rank u < G.rank v) ∧ P path
    then walkWeight G.edge path else 0

noncomputable def pathSum (G : RouteModel V) (s t : V) : ℝ :=
  routeSum G s t (fun _ => True)

noncomputable def posterior
    (G : RouteModel V) (s t : V) (P : List V → Prop) : ℝ :=
  routeSum G s t P / pathSum G s t

def visitsBlock (v : ℕ → V) (a b : ℕ) (path : List V) : Prop :=
  ∀ k ∈ Finset.Icc a b, v k ∈ path

noncomputable def blockPosterior
    (G : RouteModel V) (s t : V) (v : ℕ → V) (a b : ℕ) : ℝ :=
  posterior G s t (visitsBlock v a b)

def orderedAnchors (G : RouteModel V) (v : ℕ → V) (r : ℕ) : Prop :=
  ∀ i j, 1 ≤ i → i < j → j ≤ r → G.rank (v i) < G.rank (v j)

def nestedConfidence (p : ℕ → ℕ → ℝ) : Prop :=
  ∀ a b c d, 1 ≤ a → a ≤ c → c ≤ d → d ≤ b → p a b ≤ p c d

noncomputable def firstStart (p : ℕ → ℕ → ℝ) (threshold : ℝ) (b : ℕ) : ℕ :=
  sInf ({b + 1} ∪ {a | 1 ≤ a ∧ a ≤ b ∧ threshold ≤ p a b})

structure Block where
  start : ℕ
  stop : ℕ

/-- A feasible ordered list of inclusive blocks, with a gap between successive blocks. -/
def allowed
    (p : ℕ → ℕ → ℝ) (threshold : ℝ) (minLength blockBudget b : ℕ)
    (blocks : List Block) : Prop :=
  blocks.length ≤ blockBudget ∧
    (∀ q ∈ blocks, 1 ≤ q.start ∧ q.start ≤ q.stop ∧ q.stop ≤ b ∧
      minLength ≤ q.stop + 1 - q.start ∧ threshold ≤ p q.start q.stop) ∧
    blocks.Pairwise (fun left right => left.stop + 1 < right.start)

def prefixReward (g : ℕ → ℝ) (b : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 b, g a

def maskReward (g : ℕ → ℝ) (blocks : List Block) : ℝ :=
  (blocks.map (fun q => ∑ a ∈ Finset.Icc q.start q.stop, g a)).sum

noncomputable def optimalReward
    (g : ℕ → ℝ) (p : ℕ → ℕ → ℝ) (threshold : ℝ)
    (minLength blockBudget b : ℕ) : ℝ :=
  sSup {x | ∃ blocks, allowed p threshold minLength blockBudget b blocks ∧
    x = maskReward g blocks}

end ProfileBlocks
