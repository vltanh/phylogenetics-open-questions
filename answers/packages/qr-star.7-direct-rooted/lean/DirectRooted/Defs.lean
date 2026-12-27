module
public import Mathlib

@[expose] public section

namespace DirectRooted

open scoped BigOperators ENNReal
open MeasureTheory

abbrev Observation := Fin 15
abbrev RootedQuintet := Fin 105
abbrev Reply := Fin 3
abbrev Frequency := Observation → ℝ

structure Signature where
  equal : Finset (Observation × Observation)
  greater : Finset (Observation × Observation)

abbrev Signatures := RootedQuintet → Signature

/-- Each directed comparison of distinct rows has a certified conflict. Equalities are symmetric. -/
def Separates (sig : Signatures) : Prop :=
  ∀ r s, r ≠ s →
    (∃ i j, (i, j) ∈ (sig r).greater ∧
      ((i, j) ∈ (sig s).equal ∨ (j, i) ∈ (sig s).equal)) ∨
    (∃ i j, (i, j) ∈ (sig s).greater ∧
      ((i, j) ∈ (sig r).equal ∨ (j, i) ∈ (sig r).equal)) ∨
    (∃ i j, (i, j) ∈ (sig r).greater ∧ (j, i) ∈ (sig s).greater)

/-- The equalities and all required lower bounds on strict gaps. -/
def HasGap (row : Signature) (p : Frequency) (g : ℝ) : Prop :=
  (∀ i j, (i, j) ∈ row.equal → p i = p j) ∧
  (∀ i j, (i, j) ∈ row.greater → g ≤ p i - p j)

def Close (f p : Frequency) (e : ℝ) : Prop := ∀ i, |f i - p i| ≤ e

noncomputable def score (row : Signature) (τ : ℝ) (f : Frequency) : ℝ := by
  classical
  let terms := insert 0 <|
    (row.equal.image fun pair => |f pair.1 - f pair.2|) ∪
    (row.greater.image fun pair => τ + f pair.2 - f pair.1)
  exact terms.sup' (Finset.insert_nonempty _ _) id

def IsMinimizer (sig : Signatures) (τ : ℝ) (f : Frequency) (r : RootedQuintet) : Prop :=
  ∀ s, score (sig r) τ f ≤ score (sig s) τ f

/-- Finite decision tree of adaptive queries. -/
inductive Program (Query Tree : Type) where
  | done (tree : Tree)
  | ask (query : Query) (next : Reply → Program Query Tree)

variable {Query Quintet Edge Tree Gene : Type}

@[simp] def Program.eval (oracle : Query → Reply) : Program Query Tree → Tree
  | .done tree => tree
  | .ask query next => eval oracle (next (oracle query))

@[simp] def Program.trace (oracle : Query → Reply) : Program Query Tree → List Query
  | .done _ => []
  | .ask query next => query :: trace oracle (next (oracle query))

/-- A single geometric step of Section 4. The side sets include incident edges.
    The centroid bound on side sizes is the interface to the tree argument. -/
structure CentroidStep (Edge : Type) [DecidableEq Edge] where
  candidates : Finset Edge
  side : Reply → Finset Edge
  cover : ∀ edge ∈ candidates, ∃ reply, edge ∈ side reply
  disjoint : ∀ i j, i ≠ j → Disjoint (side i) (side j)
  inside : ∀ r, side r ⊆ candidates
  balanced : ∀ r, 2 * (side r).card ≤ candidates.card + 1

def queryBudget (n : ℕ) : ℕ := (n - 2) * Nat.clog 2 (2 * n - 3)

def PaddedPath [DecidableEq Quintet] (program : Program Query Tree)
    (truth : Query → Reply) (pad : Query → Quintet) : Finset Quintet :=
  ((program.trace truth).map pad).toFinset

/-- One locus law on complete true unrooted topologies, and the padded restrictions. -/
structure LocusModel (Gene Quintet : Type) [MeasurableSpace Gene] where
  law : Measure Gene
  isProbability : IsProbabilityMeasure law
  outcome : Quintet → Gene → Observation
  measurable_outcome : ∀ q, Measurable (outcome q)

variable [MeasurableSpace Gene]

noncomputable def iidLaw (model : LocusModel Gene Quintet) (m : ℕ) :
    Measure (Fin m → Gene) := by
  letI := model.isProbability
  exact Measure.pi (fun _ : Fin m => model.law)

noncomputable def population (model : LocusModel Gene Quintet)
    (q : Quintet) (i : Observation) : ℝ :=
  (model.law {gene | model.outcome q gene = i}).toReal

noncomputable def empirical {m : ℕ} (model : LocusModel Gene Quintet)
    (sample : Fin m → Gene) (q : Quintet) (i : Observation) : ℝ :=
  (∑ j : Fin m, if model.outcome q (sample j) = i then (1 : ℝ) else 0) / (m : ℝ)

variable [DecidableEq Quintet]

/-- The population law expected from positive-length MSC quintets on the exact path. -/
def PathHasGap (model : LocusModel Gene Quintet) (sig : Signatures)
    (program : Program Query Tree) (truth : Query → Reply) (pad : Query → Quintet)
    (trueRow : Quintet → RootedQuintet) (g : ℝ) : Prop :=
  ∀ q ∈ PaddedPath program truth pad, HasGap (sig (trueRow q)) (population model q) g

/-- A measurable choice of score minimizer, with fixed tie breaking in the paper. -/
structure Decoder (sig : Signatures) where
  select : ℝ → Frequency → RootedQuintet
  minimizes : ∀ τ f, IsMinimizer sig τ f (select τ f)
  measurable_select : ∀ τ, Measurable (select τ)

noncomputable def estimatedTree {m : ℕ} (model : LocusModel Gene Quintet)
    {sig : Signatures} (decoder : Decoder sig) (τ : ℝ)
    (program : Program Query Tree) (pad : Query → Quintet)
    (outgroup : Query → RootedQuintet → Reply) (sample : Fin m → Gene) : Tree :=
  program.eval fun query => outgroup query (decoder.select τ (empirical model sample (pad query)))

noncomputable def defaultMargin (m : ℕ) : ℝ := 1 / (Nat.sqrt (Nat.sqrt m) : ℝ)

end DirectRooted
