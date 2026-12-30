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

open scoped BigOperators
open TransversalSTAR
noncomputable section
namespace TransversalSTARChallenge

set_option linter.unusedSectionVars false
set_option warningAsError false

section

theorem literal_pruning_depth {σ α : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq α]
    (T : TransversalSTAR.Tree α) (u : σ → α) (i j : σ) :
    TransversalSTAR.Tree.optionDepth (u i) (u j) (T.retain (selected u)) = prunedDepth u i j T := by
  sorry

end

section

variable {σ α : Type*} [Fintype σ] [DecidableEq σ] [Fintype α] [DecidableEq α]

theorem prunedDepth_eq_eventDepth (T : TransversalSTAR.Tree α) (hT : T.Valid)
    (u : σ → α) (i j : σ) : prunedDepth u i j T = eventDepth u i j T := by
  sorry

theorem oriented_mean (q : σ → α → ℝ) (hq : ∀ s, ∑ a, q s a = 1)
    (L R : Finset α) (i j : σ) (hij : i ≠ j) :
    (∑ u : σ → α, jointWeight q u * orientedScore L R u i j) =
      localMean q L R i j := by
  sorry

end

section

theorem occupancy_formula {σ α : Type*} [Fintype σ] [DecidableEq σ] [Fintype α] [DecidableEq α]
    (q : σ → α → ℝ) (hq : ∀ s, ∑ a, q s a = 1)
    (T : TransversalSTAR.Tree α) (hT : T.Valid) (i j : σ) (hij : i ≠ j) :
    projectedDepth q T i j = fastDepth q i j T := by
  sorry

theorem literal_star_average {σ α : Type*} [Fintype σ] [DecidableEq σ] [Fintype α] [DecidableEq α]
    (q : σ → α → ℝ) (hq : ∀ s, ∑ a, q s a = 1)
    (T : TransversalSTAR.Tree α) (i j : σ) (hij : i ≠ j) :
    projectedSTAR q T i j = ∑ u : σ → α, jointWeight q u *
      (2 * ((Fintype.card σ : ℝ) -
        TransversalSTAR.Tree.optionDepth (u i) (u j) (T.retain (selected u)))) := by
  sorry

end

section

variable {σ α : Type*} [Fintype σ] [DecidableEq σ] [Fintype α] [DecidableEq α]

theorem star_formula (q : σ → α → ℝ) (hq : ∀ s, ∑ a, q s a = 1)
    (T : TransversalSTAR.Tree α) (hT : T.Valid) (i j : σ) (hij : i ≠ j) :
    projectedSTAR q T i j = 2 * ((Fintype.card σ : ℝ) - fastDepth q i j T) := by
  sorry

theorem uniformChoice_normalized (samples : σ → Finset α)
    (hs : ∀ s, (samples s).Nonempty) (s : σ) :
    (∑ a, uniformChoice samples s a) = 1 := by
  sorry

end

section

theorem uniform_region_count {σ α : Type*} [Fintype σ] [DecidableEq σ] [Fintype α] [DecidableEq α]
    (samples : σ → Finset α) (s : σ) (C : Finset α) :
    regionMass (uniformChoice samples) s C =
      ((samples s ∩ C).card : ℝ) / (samples s).card := by
  sorry

theorem pruned_range {σ α : Type*} [Fintype σ] [DecidableEq α]
    (u : σ → α) (i j : σ) (hne : u i ≠ u j) (T : TransversalSTAR.Tree α) (hv : T.Valid)
    (hi : u i ∈ T.leaves) (hj : u j ∈ T.leaves) :
    0 ≤ prunedDepth u i j T ∧
    prunedDepth u i j T + 2 ≤ ((T.leaves ∩ selected u).card : ℝ) := by
  sorry

theorem star_range {σ α : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype α] [DecidableEq α] (q : σ → α → ℝ) (hq : ∀ s, ∑ a, q s a = 1)
    (hn : ∀ s a, 0 ≤ q s a) (T : TransversalSTAR.Tree α) (hv : T.Valid) (i j : σ) (hij : i ≠ j)
    (hs : ∀ u, jointWeight q u ≠ 0 → u i ≠ u j ∧ u i ∈ T.leaves ∧ u j ∈ T.leaves) :
    4 ≤ projectedSTAR q T i j ∧ projectedSTAR q T i j ≤ 2 * Fintype.card σ := by
  sorry

theorem skip_pair_eq {σ : Type*} [Fintype σ] [DecidableEq σ]
    (x : σ → ℝ) (i j : σ) (hij : i ≠ j) :
    skipPair x i j = ∏ s, if s = i ∨ s = j then 1 else x s := by
  sorry

theorem fast_avoid {σ : Type*} [Fintype σ] [DecidableEq σ]
    (p : σ → ℝ) (i j : σ) (hij : i ≠ j) :
    skipPair (fun s => 1 - p s) i j = avoidOthers p i j := by
  sorry

theorem restriction_expectation {Ω U τ : Type*} [Fintype Ω] [Fintype U] [Fintype τ] [DecidableEq τ]
    (p : Ω → ℝ) (q : Ω → U → ℝ)
    (r : Ω → U → τ) (f : τ → ℝ) :
    (∑ ω, p ω * conditionalMean q (fun ω u => f (r ω u)) ω) =
      ∑ t, pushforward p q r t * f t := by
  sorry

end

section

variable {Ω U τ J : Type*} [Fintype Ω] [Fintype U] [Fintype τ] [DecidableEq τ]
    [Fintype J]

theorem mean_from_common_restriction_law (p : Ω → ℝ) (q : Ω → U → ℝ)
    (r : Ω → U → τ) (P : τ → ℝ) (hP : pushforward p q r = P) (f : τ → ℝ) :
    (∑ ω, p ω * conditionalMean q (fun ω u => f (r ω u)) ω) = ∑ t, P t * f t := by
  sorry

end

section

theorem fixed_restrictions {Ω U τ : Type*} [Fintype Ω] [Fintype U] [Fintype τ] [DecidableEq τ]
    (p : Ω → ℝ) (q : U → ℝ) (r : Ω → U → τ) (P : τ → ℝ)
    (hq : ∑ u, q u = 1)
    (hfixed : ∀ u, q u ≠ 0 → ∀ t, (∑ ω, p ω * ind (r ω u = t)) = P t) :
    pushforward p (fun _ => q) r = P := by
  sorry

theorem star_mean {σ α Ω τ : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype τ] [DecidableEq τ]
    (p : Ω → ℝ) (T : Ω → TransversalSTAR.Tree α) (q : σ → α → ℝ) (hq : ∀ s, ∑ a, q s a = 1)
    (r : Ω → (σ → α) → τ) (P : τ → ℝ) (d : τ → ℝ)
    (i j : σ) (hij : i ≠ j)
    (hfixed : ∀ u, jointWeight q u ≠ 0 → ∀ t, (∑ ω, p ω * ind (r ω u = t)) = P t)
    (hd : ∀ ω u, jointWeight q u ≠ 0 → d (r ω u) =
      2 * ((Fintype.card σ : ℝ) -
        TransversalSTAR.Tree.optionDepth (u i) (u j) ((T ω).retain (selected u)))) :
    (∑ ω, p ω * projectedSTAR q (T ω) i j) = ∑ t, P t * d t := by
  sorry

end

section

variable {Ω U τ J : Type*} [Fintype Ω] [Fintype U] [Fintype τ] [DecidableEq τ]
    [Fintype J]

theorem weighted_common_mean (w : J → ℝ) (a : J → ℝ) (μ : ℝ)
    (hw : ∑ j, w j = 1) (ha : ∀ j, a j = μ) :
    (∑ j, w j * a j) = μ := by
  sorry

end

section

theorem weight_mean {J Ω : Type*} [Fintype J] [Fintype Ω]
    (p : Ω → ℝ) (X : J → Ω → ℝ) (w : J → ℝ) (μ : ℝ)
    (hw : ∑ j, w j = 1) (hx : ∀ j, ∑ ω, p ω * X j ω = μ) :
    ∑ ω, p ω * weightEstimate w X ω = μ := by
  sorry

theorem product_restrictions {J Ω U τ : Type*} [Fintype J] [DecidableEq J]
    [Fintype Ω] [Fintype U] [Fintype τ] [DecidableEq τ]
    (p : J → Ω → ℝ) (q : J → Ω → U → ℝ) (r : J → Ω → U → τ) (P : J → τ → ℝ)
    (h : ∀ j, pushforward (p j) (q j) (r j) = P j) :
    pushforward (jointWeight p)
      (fun g => jointWeight (fun j => q j (g j)))
      (fun g u j => r j (g j) (u j)) = jointWeight P := by
  sorry

theorem output_law {J Ω U τ : Type*} [Fintype J] [DecidableEq J]
    [Fintype Ω] [Fintype U] [Fintype τ] [DecidableEq τ]
    (p : J → Ω → ℝ) (q : J → Ω → U → ℝ) (r : J → Ω → U → τ) (P : J → τ → ℝ)
    (h : ∀ j, pushforward (p j) (q j) (r j) = P j) (f : (J → τ) → ℝ) :
    (∑ g : J → Ω, jointWeight p g * ∑ u : J → U,
      jointWeight (fun j => q j (g j)) u * f (fun j => r j (g j) (u j))) =
      ∑ t, jointWeight P t * f t := by
  sorry

theorem conditional_variance_identity {Ω U : Type*} [Fintype Ω] [Fintype U]
    (p : Ω → ℝ) (q : Ω → U → ℝ) (f : Ω → U → ℝ)
    (hq : ∀ ω, ∑ u, q ω u = 1) (μ : ℝ) :
    sampledRisk p q f μ = projectedRisk p q f μ + residualRisk p q f := by
  sorry

end

section

variable {Ω U K : Type*} [Fintype Ω] [Fintype U] [Fintype K]

theorem risk_domination (p : Ω → ℝ) (q : Ω → U → ℝ) (f : Ω → U → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hq0 : ∀ ω u, 0 ≤ q ω u)
    (hq : ∀ ω, ∑ u, q ω u = 1) (μ : ℝ) :
    projectedRisk p q f μ ≤ sampledRisk p q f μ := by
  sorry

end

section

theorem all_contrasts_improve {Ω U K : Type*} [Fintype Ω] [Fintype U] [Fintype K]
    (p : Ω → ℝ) (q : Ω → U → ℝ) (X : Ω → U → K → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hq0 : ∀ ω u, 0 ≤ q ω u)
    (hq : ∀ ω, ∑ u, q ω u = 1) (c : K → ℝ) (μ : ℝ) :
    (∑ ω, p ω * ((∑ k, c k * conditionalMean q (fun ω u => X ω u k) ω) - μ)^2)
      ≤ sampledRisk p q (contrast c X) μ := by
  sorry

theorem risk_strict_iff {Ω U : Type*} [Fintype Ω] [Fintype U]
    (p : Ω → ℝ) (q : Ω → U → ℝ) (f : Ω → U → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hn : ∀ ω u, 0 ≤ q ω u)
    (hq : ∀ ω, ∑ u, q ω u = 1) (μ : ℝ) :
    projectedRisk p q f μ < sampledRisk p q f μ ↔
    ∃ ω u, 0 < p ω ∧ 0 < q ω u ∧ f ω u ≠ conditionalMean q f ω := by
  sorry

theorem variance_saving {Ω U τ : Type*} [Fintype Ω] [Fintype U] [Fintype τ] [DecidableEq τ]
    (p : Ω → ℝ) (q : Ω → U → ℝ) (r : Ω → U → τ) (P : τ → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hn : ∀ ω u, 0 ≤ q ω u)
    (hq : ∀ ω, ∑ u, q ω u = 1) (h : pushforward p q r = P)
    (f : τ → ℝ) (μ : ℝ) :
    let F := fun ω u => f (r ω u)
    let V := meanSquare P f μ
    let R := residualRisk p q F
    0 ≤ R ∧ R ≤ V ∧ meanSquare p (conditionalMean q F) μ = V - R := by
  sorry

theorem weight_risk {J Ω : Type*} [Fintype J] [Fintype Ω]
    (p : Ω → ℝ) (X : J → Ω → ℝ) (w : J → ℝ) (μ V : ℝ) (R : J → ℝ)
    (hw : ∑ j, w j = 1)
    (hm : ∀ i j, i ≠ j → (∑ ω, p ω * ((X i ω - μ) * (X j ω - μ))) = 0)
    (hv : ∀ j, meanSquare p (X j) μ = V - R j) :
    meanSquare p (weightEstimate w X) μ = weightRisk w V R := by
  sorry

theorem equal_normalized (J : Type*) [Fintype J] [Nonempty J] :
    (∑ _j : J, equalShare J) = 1 := by
  sorry

theorem weight_squares {J : Type*} [Fintype J] [Nonempty J]
    (w : J → ℝ) (hw : ∑ j, w j = 1) :
    (∑ j, w j ^ 2) = equalShare J + ∑ j, (w j - equalShare J)^2 := by
  sorry

theorem weight_identity {J : Type*} [Fintype J] [Nonempty J]
    (w : J → ℝ) (V : ℝ) (R : J → ℝ) (hw : ∑ j, w j = 1) :
    weightRisk w V R = equalShare J * V + (∑ j, (w j - equalShare J)^2) * V -
      ∑ j, w j ^ 2 * R j := by
  sorry

theorem robust_risk {J : Type*} [Fintype J] [Nonempty J]
    (w : J → ℝ) (V : ℝ) (hw : ∑ j, w j = 1) (hV : 0 < V) :
    (∀ R : J → ℝ, (∀ j, 0 ≤ R j ∧ R j ≤ V) → weightRisk w V R ≤ equalShare J * V) ↔
      ∀ j, w j = equalShare J := by
  sorry

theorem robust_among_designs {J A : Type*} [Fintype J] [Nonempty J]
    (w : J → ℝ) (V : ℝ) (R : A → J → ℝ) (hw : ∑ j, w j = 1) (hV : 0 < V)
    (hr : ∀ a j, 0 ≤ R a j ∧ R a j ≤ V)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ a, ∀ j, R a j ≤ ε) :
    (∀ a, weightRisk w V (R a) ≤ equalShare J * V) ↔
      ∀ j, w j = equalShare J := by
  sorry

theorem no_downweight {J : Type*} [Fintype J] [Nonempty J]
    (w : J → ℝ) (V : ℝ) (R : J → ℝ) (hw : ∑ j, w j = 1) (hV : 0 < V)
    (hR : ∀ j, 0 ≤ R j) (hsmall : ∀ j, 0 < R j → |w j| ≤ equalShare J)
    (hne : ∃ j, w j ≠ equalShare J) :
    weightRisk (fun _ => equalShare J) V R < weightRisk w V R := by
  sorry

theorem oracle_weights (K V R : ℝ) (hK : 0 < K) (hV : 0 < V) (hr : 0 ≤ R) (hR : R ≤ V) :
    1/(K+1) ≤ oracleShare K V R ∧ oracleShare K V R ≤ 1 ∧
    ∀ w, oneRisk K V R w = oneRisk K V R (oracleShare K V R) +
      (((K+1)*V - K*R)/K) * (w - oracleShare K V R)^2 := by
  sorry

theorem optimal_share (K V R : ℝ) (hK : 0 < K) (hV : 0 < V) (hr : 0 ≤ R) (hR : R ≤ V)
    (w : ℝ) :
    oneRisk K V R (oracleShare K V R) ≤ oneRisk K V R w ∧
    (oneRisk K V R (oracleShare K V R) = oneRisk K V R w ↔ w = oracleShare K V R) := by
  sorry

end

section

variable {Ω U τ J : Type*} [Fintype Ω] [Fintype U] [Fintype τ] [DecidableEq τ]
    [Fintype J]

theorem triple_margin (a b ahat bhat ε gap : ℝ)
    (hg : a + gap ≤ b) (he : 2 * ε < gap)
    (ha : |ahat - a| ≤ ε) (hb : |bhat - b| ≤ ε) : ahat < bhat := by
  sorry

end

section

theorem contrast_error {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (Y : Ω → ℝ) (μ : ℝ)
    (hn : ∀ ω, 0 ≤ p ω) (hp : ∑ ω, p ω = 1)
    (hμ : 0 < μ) (hy : ∑ ω, p ω * Y ω = μ) :
    (∑ ω, p ω * ind (Y ω ≤ 0)) ≤ meanSquare p Y μ / (meanSquare p Y μ + μ^2) := by
  sorry

theorem triple_error_bound {J Ω K : Type*} [Fintype J] [Fintype Ω] [Fintype K]
    (p : Ω → ℝ) (X : K → J → Ω → ℝ) (w : J → ℝ) (μ V : K → ℝ) (R : K → J → ℝ)
    (hn : ∀ ω, 0 ≤ p ω) (hp : ∑ ω, p ω = 1) (hw : ∑ j, w j = 1)
    (hμ : ∀ k, 0 < μ k) (hx : ∀ k j, ∑ ω, p ω * X k j ω = μ k)
    (hm : ∀ k i j, i ≠ j → (∑ ω, p ω * ((X k i ω - μ k) * (X k j ω - μ k))) = 0)
    (hv : ∀ k j, meanSquare p (X k j) (μ k) = V k - R k j) :
    (∑ ω, p ω * ind (∃ k, weightEstimate w (X k) ω ≤ 0)) ≤
      ∑ k, weightRisk w (V k) (R k) / (weightRisk w (V k) (R k) + μ k ^ 2) := by
  sorry

theorem witness_valid : witness.Valid := by
  sorry

theorem witness_pruning_false : witness.retain (selected (witnessChoice false)) =
    some (.fork (.fork (.leaf 0) (.leaf 2)) (.fork (.leaf 3) (.leaf 4))) := by
  sorry

theorem witness_pruning_true : witness.retain (selected (witnessChoice true)) =
    some (.fork (.fork (.leaf 2) (.leaf 1)) (.fork (.leaf 3) (.leaf 4))) := by
  sorry

theorem witness_values :
    witnessRaw 0 1 = 7 ∧ witnessRaw 2 3 = 8 ∧ witnessRaw 0 2 = 10 ∧
      witnessProjected 0 1 = 6 ∧ witnessProjected 2 3 = 6 ∧ witnessProjected 0 2 = 8 := by
  sorry

theorem no_scalar_correction :
    ¬∃ w c : ℝ, ∀ i j : Fin 4, i ≠ j → w * witnessRaw i j + c = witnessProjected i j := by
  sorry

theorem root_first_merger (k : ℕ) :
    (rootMoments (k+2)).1 =
      (2/(k+2 : ℝ))*((rootMoments (k+1)).1 + 1) +
      (1-2/(k+2 : ℝ))*(rootMoments (k+1)).1 ∧
    (rootMoments (k+2)).2 =
      (2/((k+2 : ℝ)*(k+1 : ℝ)))*(rootMoments (k+1)).1 +
      (1-2/((k+2 : ℝ)*(k+1 : ℝ)))*(rootMoments (k+1)).2 := by
  sorry

theorem lineage_masses (x : ℝ) (hx : 0 < x) (hlt : x < 1) :
    let two := 3*(x-x^3)/2
    let one := 1-x^3-two
    0 < x^3 ∧ 0 < two ∧ 0 < one ∧ one + two + x^3 = 1 := by
  sorry

theorem single_pair_contrasts (x : ℝ) :
    oneDistance x ordinaryPair = oneDistance x otherPair ∧
    oneDistance x acrossPair - oneDistance x ordinaryPair = 2 * (1-x) * (x+3) / 3 := by
  sorry

theorem duplicated_pair_contrast (x u : ℝ) :
    fullDistance x u otherPair otherPair - fullDistance x u ordinaryPair extraPair =
      u * (1-x)^2 * (5*x^2 + 6*x + 12) / 18 := by
  sorry

theorem mean_scalar_obstruction (x u : ℝ) (hx : 0 < x) (hlt : x < 1) (hu : 0 < u) :
    ¬∃ w c : ℝ,
      w * fullDistance x u ordinaryPair extraPair + c = oneDistance x ordinaryPair ∧
      w * fullDistance x u otherPair otherPair + c = oneDistance x otherPair ∧
      w * fullDistance x u acrossPair acrossPair + c = oneDistance x acrossPair := by
  sorry

theorem merger_bounds (k : ℕ) :
    (rootMoments (k+3)).1 ≥ (rootMoments (k+3)).2 ∧
    (rootMoments (k+3)).2 ≥ 1/3 := by
  sorry

theorem time_factor (k : ℕ) :
    (∏ i ∈ Finset.range k,
      (((i : ℝ)+3)*((i : ℝ)+2))/(((i : ℝ)+4)*((i : ℝ)+1))) =
      3*((k : ℝ)+1)/((k : ℝ)+3) ∧ 3*((k : ℝ)+1)/((k : ℝ)+3) < 3 := by
  sorry

theorem positive_depth_gap {J : Type*} [Fintype J] (p : J → ℝ) (k : J → ℕ)
    (failure bad : J → ℝ) (r x : ℝ)
    (hp : ∀ j, 0 ≤ p j) (hs : ∃ j, 0 < p j)
    (hr : 2 ≤ r) (hx : 0 ≤ x) (hsmall : 4*(3*r+4)*x < 1)
    (hf : ∀ j, 0 ≤ failure j ∧ failure j ≤ 4*x)
    (hb : ∀ j, -(r+1) ≤ bad j) :
    0 < ∑ j, p j * ((1 - failure j) * (rootMoments (k j + 3)).2 + failure j * bad j) := by
  sorry

theorem mismatch_from_depth_gap (x r d e : ℝ) (hx : 0 < x) (hlt : x < 1)
    (hd : e < d) :
    ¬∃ w c z : ℝ, w * (2*(r+3-d)) + c = oneDistance x ordinaryPair ∧
      w * (2*(r+3-e)) + c = oneDistance x otherPair ∧
      w * z + c = oneDistance x acrossPair := by
  sorry

end

end TransversalSTARChallenge
