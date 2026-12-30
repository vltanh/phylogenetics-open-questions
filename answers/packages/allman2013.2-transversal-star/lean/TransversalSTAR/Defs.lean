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

@[expose] public section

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

/-- Restriction by leaf deletion and suppression of every unary vertex. -/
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

/-- Polynomial evaluation from child occupancy masses. -/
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

/-- Mean squared error of the conditional mean at a fixed target. -/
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

/-- Individuals 0 and 1 belong to A, and individuals 2, 3 and 4 to B, C and D respectively. -/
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


section Computation

def nonzeroPart (z : ℝ) : ℝ := if z = 0 then 1 else z

/-- Zero counts and a nonzero product support constant-time pair exclusions. -/
def skipPair {σ : Type*} [Fintype σ] (x : σ → ℝ) (i j : σ) : ℝ :=
  if (Finset.univ.filter (fun s => x s = 0)).card >
      (if x i = 0 then 1 else 0) + (if x j = 0 then 1 else 0)
  then 0
  else (∏ s, nonzeroPart (x s)) / (nonzeroPart (x i) * nonzeroPart (x j))

end Computation

section Estimation

variable {Ω J : Type*} [Fintype Ω] [Fintype J]

def weightEstimate (w : J → ℝ) (X : J → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ j, w j * X j ω

def meanSquare (p : Ω → ℝ) (Y : Ω → ℝ) (μ : ℝ) : ℝ :=
  ∑ ω, p ω * (Y ω - μ) ^ 2

def weightRisk (w : J → ℝ) (V : ℝ) (R : J → ℝ) : ℝ :=
  ∑ j, w j ^ 2 * (V - R j)

def equalShare (J : Type*) [Fintype J] : ℝ := (Fintype.card J : ℝ)⁻¹

/-- K ordinary loci share weight 1-w. The exceptional locus saves variance R. -/
def oneRisk (K V R w : ℝ) : ℝ := (1-w)^2 * V / K + w^2 * (V - R)

def oracleShare (K V R : ℝ) : ℝ := V / ((K+1)*V - K*R)

end Estimation

section SymmetricQuartet

/-- Expected depths of a distinguished lineage and of the MRCA of two lineages
in a Kingman tree started from k lineages. The first coordinate counts the
attachment depth of a lineage entering the ancestral population. -/
def rootMoments : ℕ → ℝ × ℝ
  | 0 => (0,0)
  | 1 => (0,0)
  | k+2 =>
    let prev := rootMoments (k+1)
    (prev.1 + 2/(k+2 : ℝ),
     prev.2 + (prev.1 - prev.2) * 2 / ((k+2 : ℝ)*(k+1 : ℝ)))

/-- Depths relative to the species-tree root population. The populations
AB and CD leave i and j lineages. The pair under study lies within AB. -/
def ordinaryPair (i j : ℕ) : ℝ :=
  let d := rootMoments (i+j)
  if i = 1 then d.1 else d.2

def extraPair (i j : ℕ) : ℝ :=
  let d := rootMoments (i+j)
  if i = 1 then d.1 + 1/3 else if i = 2 then (d.1 + 2*d.2)/3 else d.2

def otherPair (i j : ℕ) : ℝ := ordinaryPair j i

def acrossPair (i j : ℕ) : ℝ := (rootMoments (i+j)).2

/-- Average over independent lineage counts entering the ancestral population.
x is the probability of no merger of a single pair along an internal branch. -/
def ordinaryMean (x : ℝ) (f : ℕ → ℕ → ℝ) : ℝ :=
  (1-x) * ((1-x)*f 1 1 + x*f 1 2) +
    x * ((1-x)*f 2 1 + x*f 2 2)

def extraMean (x : ℝ) (f : ℕ → ℕ → ℝ) : ℝ :=
  let two := 3 * (x - x^3) / 2
  (1 - x^3 - two) * ((1-x)*f 1 1 + x*f 1 2) +
    two * ((1-x)*f 2 1 + x*f 2 2) +
    x^3 * ((1-x)*f 3 1 + x*f 3 2)

/-- u is the probability that the two A lineages survive the pendant population. -/
def fullDistance (x u : ℝ) (ordinary extra : ℕ → ℕ → ℝ) : ℝ :=
  2 * (5 - ((1-u)*ordinaryMean x ordinary + u*extraMean x extra))

def oneDistance (x : ℝ) (f : ℕ → ℕ → ℝ) : ℝ :=
  2 * (4 - ordinaryMean x f)

end SymmetricQuartet

end

end TransversalSTAR
