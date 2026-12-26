import Mathlib

open scoped BigOperators
open MeasureTheory

noncomputable section
open scoped Classical
namespace TerminalReduction

/-- Gene copies are separate vertices, even when their species labels coincide. -/
structure GeneTree (vertices species : ℕ) where
  adjacent : Fin vertices → Fin vertices → Prop
  label : Fin vertices → Option (Fin species)

def SimplePath {v : ℕ} (adjacent : Fin v → Fin v → Prop)
    (a b : Fin v) (path : List (Fin v)) : Prop :=
  path.head? = some a ∧ path.getLast? = some b ∧
    path.IsChain adjacent ∧ path.Nodup

def IsBinaryTree {v n : ℕ} (G : GeneTree v n) : Prop := by
  classical
  exact (∀ a b, G.adjacent a b ↔ G.adjacent b a) ∧
  (∀ a, ¬ G.adjacent a a) ∧
  (∀ a b, ∃! path : List (Fin v), SimplePath G.adjacent a b path) ∧
    (∀ a, (Finset.univ.filter (G.adjacent a)).card =
      if (G.label a).isSome then 1 else 3)

def Edge {v n : ℕ} (G : GeneTree v n) :=
  {e : Fin v × Fin v // G.adjacent e.1 e.2}

def Side {v n : ℕ} (G : GeneTree v n) (a b u : Fin v) : Prop :=
  ∃ path, SimplePath (fun x y => G.adjacent x y ∧
    ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a))) a u path

noncomputable def sideSpecies {v n : ℕ} (G : GeneTree v n) (a b : Fin v) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun x => ∃ u, G.label u = some x ∧ Side G a b u

noncomputable def rootCostTerm {n : ℕ} (A B : Finset (Fin n)) : ℕ := by
  classical
  exact if Disjoint A B then 0 else
    1 + (if A ⊆ B then 0 else 1) + (if B ⊆ A then 0 else 1)

def FacesRoot {v n : ℕ} {G : GeneTree v n} (e : Edge G) (u p : Fin v) : Prop :=
  G.adjacent u p ∧ (if u = e.val.1 then p = e.val.2 else Side G p u e.val.1)

def ChildPair {v n : ℕ} {G : GeneTree v n} (e : Edge G)
    (u a b : Fin v) : Prop :=
  a ≠ b ∧ G.adjacent u a ∧ G.adjacent u b ∧
    ¬ FacesRoot e u a ∧ ¬ FacesRoot e u b

noncomputable def persistCost {v n : ℕ} {G : GeneTree v n}
    (e : Edge G) (u : Fin v) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin v × Fin v)).filter
    (fun ab => ab.1 < ab.2 ∧ ChildPair e u ab.1 ab.2)).sum
      (fun ab => rootCostTerm (sideSpecies G ab.1 u) (sideSpecies G ab.2 u))

noncomputable def rootScore {v n : ℕ} {G : GeneTree v n} (e : Edge G) : ℕ :=
  rootCostTerm (sideSpecies G e.val.1 e.val.2) (sideSpecies G e.val.2 e.val.1) +
    ∑ u : Fin v, persistCost e u

def RootMinimum {v n : ℕ} {G : GeneTree v n} (e : Edge G) : Prop :=
  ∀ f : Edge G, rootScore e ≤ rootScore f

def EqualOrDisjoint {n : ℕ} (A B : Finset (Fin n)) : Prop :=
  A = B ∨ Disjoint A B

def LossFreeSets {v n : ℕ} {G : GeneTree v n} (e : Edge G) : Prop :=
  EqualOrDisjoint (sideSpecies G e.val.1 e.val.2) (sideSpecies G e.val.2 e.val.1) ∧
    ∀ u a b, ChildPair e u a b →
      EqualOrDisjoint (sideSpecies G a u) (sideSpecies G b u)

abbrev Quartet (n : ℕ) := Fin 4 ↪ Fin n

inductive Split where
  | ab_cd | ac_bd | ad_bc
  deriving DecidableEq, Fintype


def separated {v n : ℕ} {G : GeneTree v n} (e : Edge G) (a b c d : Fin v) : Prop :=
  (Side G e.val.1 e.val.2 a ∧ Side G e.val.1 e.val.2 b ∧
    Side G e.val.2 e.val.1 c ∧ Side G e.val.2 e.val.1 d) ∨
  (Side G e.val.2 e.val.1 a ∧ Side G e.val.2 e.val.1 b ∧
    Side G e.val.1 e.val.2 c ∧ Side G e.val.1 e.val.2 d)

def Displays {v n : ℕ} (G : GeneTree v n) (q : Fin 4 → Fin v) (s : Split) : Prop :=
  ∃ e : Edge G, match s with
    | .ab_cd => separated e (q 0) (q 1) (q 2) (q 3)
    | .ac_bd => separated e (q 0) (q 2) (q 1) (q 3)
    | .ad_bc => separated e (q 0) (q 3) (q 1) (q 2)

def IsAnchor {v n : ℕ} (G : GeneTree v n) (q : Fin 4 → Fin v) (u : Fin v) : Prop :=
  G.label u = none ∧ ∀ w, G.adjacent u w → ∃ i, Side G w u (q i)

/-- A strict persistent ancestor lies strictly on the path from the leafward
    vertex to the root edge. The inserted root is represented by `none`. -/
def Ancestor {v n : ℕ} {G : GeneTree v n}
    (e : Edge G) (a b : Option (Fin v)) : Prop :=
  a = none ∨ a = b ∨ ∃ u w z, a = some u ∧ b = some w ∧
    G.adjacent u z ∧ ¬ FacesRoot e u z ∧ Side G z u w

def AnchorLCA {v n : ℕ} {G : GeneTree v n}
    (e : Edge G) (a b : Fin v) (u : Option (Fin v)) : Prop :=
  Ancestor e u (some a) ∧ Ancestor e u (some b) ∧
    ∀ w, Ancestor e w (some a) → Ancestor e w (some b) → Ancestor e w u

noncomputable def RootSpeciation {v n : ℕ} {G : GeneTree v n}
    (e : Edge G) (a : Option (Fin v)) : Prop :=
  match a with
  | none => rootCostTerm (sideSpecies G e.val.1 e.val.2) (sideSpecies G e.val.2 e.val.1) = 0
  | some u => persistCost e u = 0

def TripleLCA {v n : ℕ} {G : GeneTree v n}
    (e : Edge G) (triple : Fin 3 → Fin v) (u : Option (Fin v)) : Prop :=
  (∀ i, Ancestor e u (some (triple i))) ∧
    ∀ w, (∀ i, Ancestor e w (some (triple i))) → Ancestor e w u

def SpeciationTriple {v n : ℕ} {G : GeneTree v n}
    (e : Edge G) (triple : Fin 3 → Fin v) : Prop :=
  ∃ u, TripleLCA e triple u ∧ RootSpeciation e u

def Admitted {v n : ℕ} {G : GeneTree v n}
    (e : Edge G) (Q : Quartet n) (q : Fin 4 → Fin v) : Prop :=
  (∀ i, G.label (q i) = some (Q i)) ∧
    ∀ trip : Fin 3 ↪ Fin 4, SpeciationTriple e (fun i => q (trip i))

noncomputable def classes {v n : ℕ} {G : GeneTree v n} (e : Edge G)
    (Q : Quartet n) (s : Split) : Finset (Option (Fin v)) := by
  classical
  exact Finset.univ.filter fun u => ∃ (q : Fin 4 → Fin v) (a b : Fin v),
    Admitted e Q q ∧ Displays G q s ∧ a ≠ b ∧
    IsAnchor G q a ∧ IsAnchor G q b ∧ AnchorLCA e a b u

/-- The selected edge on the observed tree, which can be absent on extinction. -/
structure Family (species : ℕ) where
  vertices : ℕ
  tree : GeneTree vertices species
  observed : Option (Edge tree)
  pureCount : Fin species → ℕ
  pureDuration : ℝ
  marked : Prop
  eventFree : Prop

def ValidFamily {n : ℕ} (F : Family n) : Prop :=
  ∀ e ∈ F.observed, IsBinaryTree F.tree ∧ RootMinimum e

def Family.withRoot {n : ℕ} (F : Family n) (r : Option (Edge F.tree)) : Family n :=
  { F with observed := r }

def AllowedRoot {n : ℕ} (F : Family n) (r : Option (Edge F.tree)) : Prop :=
  r.isSome = F.observed.isSome ∧ ValidFamily (F.withRoot r)

noncomputable def score {n : ℕ} (F : Family n) (Q : Quartet n) (s : Split) : ℝ :=
  match F.observed with
  | none => 0
  | some e => (classes e Q s).card

def margin {n : ℕ} (F : Family n) (S : Quartet n → Split)
    (Q : Quartet n) (alt : Split) : ℝ := score F Q (S Q) - score F Q alt

/-- A finite graph realization of expanding one retained tip by a monochromatic
pendant binary subtree. Both trees are required to be binary in the statements. -/
structure PendantExpansion {v w n : ℕ} (base : GeneTree v n) (full : GeneTree w n) where
  keep : Fin v ↪ Fin w
  tip : Fin v
  stem : Fin v
  species : Fin n
  baseTip : base.label tip = some species
  entering : base.adjacent tip stem
  rootOfExpanded : full.label (keep tip) = none
  otherSpecies : ∃ a y, y ≠ species ∧ base.label a = some y
  retainedEdges : ∀ a b, full.adjacent (keep a) (keep b) ↔ base.adjacent a b
  retainedLabels : ∀ a, a ≠ tip → full.label (keep a) = base.label a
  attachment : ∀ a u, u ∉ Set.range keep → full.adjacent (keep a) u → a = tip
  sameSpecies : ∀ u y, u ∉ Set.range keep → full.label u = some y → y = species

namespace PendantExpansion
variable {v w n : ℕ} {base : GeneTree v n} {full : GeneTree w n}
  (E : PendantExpansion base full)

def liftEdge (e : Edge base) : Edge full :=
  ⟨(E.keep e.val.1, E.keep e.val.2), (E.retainedEdges _ _).2 e.property⟩

def stemEdge : Edge base :=
  ⟨(E.tip,E.stem), E.entering⟩

def retained (e : Edge full) : Prop :=
  ∃ r : Edge base, E.liftEdge r = e

end PendantExpansion

structure BoundaryModel (Ω : Type*) [MeasurableSpace Ω] (n : ℕ) where
  law : Measure Ω
  family : Ω → Family n
  count : Ω → Fin n → ℕ
  duplicated : Ω → Prop
  sufficientlyRetained : Quartet n → Ω → Prop
  good : Quartet n → Ω → Prop
  survival : Fin n → ℝ
  p₀ : ℝ
  pathSurvival : Quartet n → ℝ

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

noncomputable def total (M : BoundaryModel Ω n) (x : Ω) : ℝ :=
  ∑ i, (M.count x i : ℝ)

noncomputable def presence (M : BoundaryModel Ω n) (Q : Quartet n) (x : Ω) : ℝ :=
  ∏ i : Fin 4, (1 - (1 - M.survival (Q i)) ^ M.count x (Q i))

noncomputable def survivalProduct (M : BoundaryModel Ω n) (Q : Quartet n) : ℝ :=
  ∏ i : Fin 4, M.survival (Q i)

noncomputable def badPresence (M : BoundaryModel Ω n) (x : Ω) (Q : Quartet n) : ℝ := by
  classical
  exact if M.duplicated x then total M x * presence M Q x else 0

noncomputable def badMixed (M : BoundaryModel Ω n) (x : Ω) (Q : Quartet n) : ℝ := by
  classical
  exact if M.duplicated x then total M x * ∏ i : Fin 4, (M.count x (Q i) : ℝ) else 0

noncomputable def lower (M : BoundaryModel Ω n) (Q : Quartet n) (x : Ω) : ℝ := by
  classical
  exact (if M.good Q x then 1 else 0) -
    (if M.duplicated x ∧ M.sufficientlyRetained Q x then total M x else 0)

noncomputable def sensitiveMargin (M : BoundaryModel Ω n) (Q : Quartet n) : ℝ :=
  M.p₀ * M.pathSurvival Q * survivalProduct M Q - ∫ x, badPresence M x Q ∂M.law

noncomputable def uniformCoefficient (M : BoundaryModel Ω n) (Q : Quartet n) : ℝ :=
  M.p₀ * M.pathSurvival Q - ∫ x, badMixed M x Q ∂M.law

/-- The probabilistic specification of a pure ancestral Yule coupling and its
independent terminal thinning, before integrating the lower envelope. -/
structure BoundaryLaws (M : BoundaryModel Ω n) (S : Quartet n → Split) : Prop where
  probability : IsProbabilityMeasure M.law
  survivalValid : ∀ i, 0 < M.survival i ∧ M.survival i ≤ 1
  goodPositive : ∀ x Q, M.good Q x → 1 ≤ total M x
  goodDisjoint : ∀ x Q, M.good Q x → ¬ M.duplicated x
  goodMeasurable : ∀ Q, MeasurableSet {x | M.good Q x}
  goodProbability : ∀ Q, (M.law {x | M.good Q x}).toReal =
    M.p₀ * M.pathSurvival Q * survivalProduct M Q
  thinningLaw : ∀ Q, (∫ x, (by
    classical
    exact if M.duplicated x ∧ M.sufficientlyRetained Q x then total M x else 0) ∂M.law) =
      ∫ x, badPresence M x Q ∂M.law
  sufficientObservations : ∀ x Q alt, alt ≠ S Q → ∀ e, AllowedRoot (M.family x) e →
    lower M Q x ≤ margin ((M.family x).withRoot e) S Q alt
  lowerIntegrable : ∀ Q, Integrable (lower M Q) M.law
  lowerSquareIntegrable : ∀ Q, Integrable (fun x => (lower M Q x)^2) M.law
  presenceIntegrable : ∀ Q, Integrable (fun x => badPresence M x Q) M.law
  mixedIntegrable : ∀ Q, Integrable (fun x => badMixed M x Q) M.law
  countSquareIntegrable : Integrable (fun x => (total M x)^2) M.law

noncomputable def marginFailure {k : ℕ} (M : BoundaryModel Ω n)
    (xs : Fin k → Ω) : Prop :=
  ∃ Q : Quartet n, ∑ i, lower M Q (xs i) ≤ 0

end TerminalReduction
