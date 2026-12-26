import Mathlib

/-!
Canonical, theorem-free definitions for transversal STAR.
All probabilities are finite sums.  No continuous-time coalescent is postulated.
-/

namespace TransversalSTAR

open scoped BigOperators

noncomputable section

inductive Tree (α : Type*) where
  | leaf : α → Tree α
  | fork : Tree α → Tree α → Tree α
  deriving DecidableEq

namespace Tree

variable {α : Type*} [DecidableEq α]

def leaves : Tree α → Finset α
  | .leaf a => {a}
  | .fork l r => leaves l ∪ leaves r

/-- Distinct individual labels, including between the two children of each vertex. -/
def Valid : Tree α → Prop
  | .leaf _ => True
  | .fork l r => Valid l ∧ Valid r ∧ Disjoint l.leaves r.leaves

/-- Literal restriction: delete unselected leaves and suppress every unary vertex. -/
def retain (S : Finset α) : Tree α → Option (Tree α)
  | .leaf a => if a ∈ S then some (.leaf a) else none
  | .fork l r =>
      match retain S l, retain S r with
      | none, none => none
      | some l', none => some l'
      | none, some r' => some r'
      | some l', some r' => some (.fork l' r')

def optionLeaves : Option (Tree α) → Finset α
  | none => ∅
  | some T => T.leaves

/-- Ordinary MRCA depth in a materialized tree, root at depth zero. -/
def mrcaDepth (a b : α) : Tree α → ℝ
  | .leaf _ => 0
  | .fork l r =>
      if a ∈ l.leaves ∧ b ∈ l.leaves then mrcaDepth a b l + 1
      else if a ∈ r.leaves ∧ b ∈ r.leaves then mrcaDepth a b r + 1
      else 0

def optionDepth (a b : α) : Option (Tree α) → ℝ
  | none => 0
  | some T => mrcaDepth a b T

end Tree

noncomputable def ind (p : Prop) : ℝ := by
  classical
  exact if p then 1 else 0

section Sampling

variable {σ α : Type*} [Fintype σ] [DecidableEq σ] [Fintype α] [DecidableEq α]

/-- The product law for independent, possibly nonuniform, choices within species. -/
def jointWeight (q : σ → α → ℝ) (u : σ → α) : ℝ := ∏ s, q s (u s)

def selected (u : σ → α) : Finset α := Finset.univ.image u

def regionMass (q : σ → α → ℝ) (s : σ) (C : Finset α) : ℝ :=
  ∑ a, q s a * ind (a ∈ C)

def uniformChoice (samples : σ → Finset α) (s : σ) (a : α) : ℝ :=
  ind (a ∈ samples s) / (samples s).card

def avoidOthers (p : σ → ℝ) (i j : σ) : ℝ :=
  ∏ s, if s = i ∨ s = j then 1 else 1 - p s

/-- One orientation of a surviving branching ancestor of the selected pair. -/
def orientedEvent (L R : Finset α) (u : σ → α) (i j : σ) : Prop :=
  (u i ∈ L ∧ u j ∈ L) ∧ ∃ s, s ≠ i ∧ s ≠ j ∧ u s ∈ R

noncomputable def orientedScore (L R : Finset α) (u : σ → α) (i j : σ) : ℝ :=
  ind (orientedEvent L R u i j)

noncomputable def localMean (q : σ → α → ℝ) (L R : Finset α) (i j : σ) : ℝ :=
  regionMass q i L * regionMass q j L *
    (1 - avoidOthers (fun s => regionMass q s R) i j)

/--
MRCA depth after retaining the chosen leaves and suppressing unary vertices.
The recursion follows the child containing both endpoints.  A traversed ancestor
counts exactly when its other child contains at least one retained leaf.
The intended inputs choose distinct individuals from disjoint species sample sets.
-/
noncomputable def prunedDepth (u : σ → α) (i j : σ) : Tree α → ℝ
  | .leaf _ => 0
  | .fork l r =>
      if u i ∈ l.leaves ∧ u j ∈ l.leaves then
        prunedDepth u i j l + ind (∃ s, u s ∈ r.leaves)
      else if u i ∈ r.leaves ∧ u j ∈ r.leaves then
        prunedDepth u i j r + ind (∃ s, u s ∈ l.leaves)
      else 0

/-- The all-vertices expansion, independently defined from the path recursion. -/
noncomputable def eventDepth (u : σ → α) (i j : σ) : Tree α → ℝ
  | .leaf _ => 0
  | .fork l r =>
      eventDepth u i j l + eventDepth u i j r +
        orientedScore l.leaves r.leaves u i j +
        orientedScore r.leaves l.leaves u i j

noncomputable def projectedDepth (q : σ → α → ℝ) (T : Tree α) (i j : σ) : ℝ :=
  ∑ u : σ → α, jointWeight q u * prunedDepth u i j T

/-- Polynomial evaluation from child occupancy masses; no transversals are enumerated. -/
noncomputable def fastDepth (q : σ → α → ℝ) (i j : σ) : Tree α → ℝ
  | .leaf _ => 0
  | .fork l r =>
      fastDepth q i j l + fastDepth q i j r +
        localMean q l.leaves r.leaves i j +
        localMean q r.leaves l.leaves i j

noncomputable def projectedSTAR (q : σ → α → ℝ) (T : Tree α) (i j : σ) : ℝ :=
  if i = j then 0 else 2 * ((Fintype.card σ : ℝ) - projectedDepth q T i j)

end Sampling

section FiniteProbability

variable {Ω U K : Type*} [Fintype Ω] [Fintype U] [Fintype K]

def conditionalMean (q : Ω → U → ℝ) (f : Ω → U → ℝ) (ω : Ω) : ℝ :=
  ∑ u, q ω u * f ω u

/-- A common target is allowed: this also gives mean-square-error domination. -/
def projectedRisk (p : Ω → ℝ) (q : Ω → U → ℝ) (f : Ω → U → ℝ) (μ : ℝ) : ℝ :=
  ∑ ω, p ω * (conditionalMean q f ω - μ) ^ 2

def sampledRisk (p : Ω → ℝ) (q : Ω → U → ℝ) (f : Ω → U → ℝ) (μ : ℝ) : ℝ :=
  ∑ ω, p ω * ∑ u, q ω u * (f ω u - μ) ^ 2

def residualRisk (p : Ω → ℝ) (q : Ω → U → ℝ) (f : Ω → U → ℝ) : ℝ :=
  ∑ ω, p ω * ∑ u, q ω u * (f ω u - conditionalMean q f ω) ^ 2

def contrast (c : K → ℝ) (X : Ω → U → K → ℝ) (ω : Ω) (u : U) : ℝ :=
  ∑ k, c k * X ω u k

noncomputable def pushforward {τ : Type*} [Fintype τ] [DecidableEq τ]
    (p : Ω → ℝ) (q : Ω → U → ℝ) (r : Ω → U → τ) (t : τ) : ℝ :=
  ∑ ω, p ω * ∑ u, q ω u * ind (r ω u = t)

end FiniteProbability

/-- Individuals 0,1 belong to A; 2 to B; 3 to C; 4 to D. -/
def witness : Tree (Fin 5) :=
  .fork (.fork (.fork (.leaf 0) (.leaf 2)) (.leaf 1)) (.fork (.leaf 3) (.leaf 4))

def witnessChoice (b : Bool) (s : Fin 4) : Fin 5 :=
  if s = 0 then (if b then 1 else 0)
  else if s = 1 then 2 else if s = 2 then 3 else 4

def witnessRaw (i j : Fin 4) : ℝ :=
  2 * (5 - (witness.mrcaDepth (witnessChoice false i) (witnessChoice false j) +
    witness.mrcaDepth (witnessChoice true i) (witnessChoice true j)) / 2)

def witnessProjected (i j : Fin 4) : ℝ :=
  2 * (4 - (prunedDepth (witnessChoice false) i j witness +
    prunedDepth (witnessChoice true) i j witness) / 2)

end

end TransversalSTAR
