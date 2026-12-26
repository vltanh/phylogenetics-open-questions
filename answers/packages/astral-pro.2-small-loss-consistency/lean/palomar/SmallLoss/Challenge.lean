import Mathlib

open scoped BigOperators
open MeasureTheory

namespace SmallLoss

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

noncomputable instance {n : ℕ} : Fintype (Quartet n) := inferInstanceAs (Fintype (Fin 4 ↪ Fin n))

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

noncomputable def margin {n : ℕ} (F : Family n) (S : Quartet n → Split)
    (Q : Quartet n) (alt : Split) : ℝ := score F Q (S Q) - score F Q alt

def copyCount {n : ℕ} (F : Family n) : ℕ := ∑ x, F.pureCount x

noncomputable def lowerScore {n : ℕ} (F : Family n) : ℝ := by
  classical
  exact (if F.eventFree then 1 else 0) - (if F.marked then copyCount F else 0)

structure Rates where
  duplication : ℝ
  loss : ℝ
  totalLength : ℝ
  height : ℝ

noncomputable def secondBound (n : ℕ) (R : Rates) : ℝ :=
  2 * (n : ℝ)^2 * Real.exp (2 * R.duplication * R.height)

noncomputable def eventFreeProbability (R : Rates) : ℝ :=
  Real.exp (-(R.duplication + R.loss) * R.totalLength)

noncomputable def delta (n : ℕ) (R : Rates) : ℝ :=
  eventFreeProbability R - R.loss * R.height * secondBound n R

/-- The probability-space quantities from the coupling proof, with the
    elementary Yule and independent-marking calculations exposed. -/
structure Coupling {Ω : Type} [MeasurableSpace Ω] (n : ℕ) where
  measure : Measure Ω
  family : Ω → Family n
  pathLength : Fin n → ℝ

noncomputable def markedCopies {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (C : Coupling (Ω := Ω) n) (x : Ω) : ℝ := by
  classical
  exact if (C.family x).marked then (copyCount (C.family x) : ℝ) else 0

noncomputable def independentMarkExpectation {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (C : Coupling (Ω := Ω) n) (R : Rates) (x : Ω) : ℝ :=
  copyCount (C.family x) * (1 - Real.exp (-R.loss * (C.family x).pureDuration))

structure CouplingLaws {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (C : Coupling (Ω := Ω) n) (R : Rates) : Prop where
  probability : IsProbabilityMeasure C.measure
  duplication_nonneg : 0 ≤ R.duplication
  loss_nonneg : 0 ≤ R.loss
  length_nonneg : 0 ≤ R.totalLength
  path_bounds : ∀ i, 0 ≤ C.pathLength i ∧ C.pathLength i ≤ R.height
  family_valid : ∀ x, ValidFamily (C.family x)
  copy_nonempty : ∀ x, 1 ≤ copyCount (C.family x)
  total_duration_bound : ∀ x, 0 ≤ (C.family x).pureDuration ∧
    (C.family x).pureDuration ≤ R.height * copyCount (C.family x)
  disjoint_events : ∀ x, (C.family x).eventFree → ¬ (C.family x).marked
  event_measurable : MeasurableSet {x | (C.family x).eventFree}
  marked_integrable : Integrable (markedCopies C) C.measure
  copy_square_integrable : Integrable (fun x => (copyCount (C.family x) : ℝ)^2) C.measure
  individual_square_integrable : ∀ i,
    Integrable (fun x => ((C.family x).pureCount i : ℝ)^2) C.measure
  event_probability : (C.measure {x | (C.family x).eventFree}).toReal =
    eventFreeProbability R
  conditional_mark_integration : (∫ x, markedCopies C x ∂C.measure) =
    ∫ x, independentMarkExpectation C R x ∂C.measure
  yule_second_moment : ∀ i,
    (∫ x, ((C.family x).pureCount i : ℝ)^2 ∂C.measure) =
      2 * Real.exp (2 * R.duplication * C.pathLength i) -
        Real.exp (R.duplication * C.pathLength i)

/-- Combinatorial consequences of exact leaf observations under the coupling.
    The unmarked implication uses Theorem 1 and the published Proposition 3. -/
structure ExactGeneObservations {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (C : Coupling (Ω := Ω) n) (S : Quartet n → Split) : Prop where
  score_bound : ∀ x r, AllowedRoot (C.family x) r →
    ∀ Q alt, |margin ((C.family x).withRoot r) S Q alt| ≤ copyCount (C.family x)
  unmarked : ∀ x r, AllowedRoot (C.family x) r → ¬ (C.family x).marked →
    ∀ Q alt, alt ≠ S Q → 0 ≤ margin ((C.family x).withRoot r) S Q alt
  event_free : ∀ x r, AllowedRoot (C.family x) r → (C.family x).eventFree →
    ∀ Q alt, alt ≠ S Q → margin ((C.family x).withRoot r) S Q alt = 1
  margin_measurable : ∀ Q alt, AEStronglyMeasurable (fun x => margin (C.family x) S Q alt) C.measure

noncomputable def iidSamples {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (C : Coupling (Ω := Ω) n) (k : ℕ) : Measure (Fin k → Ω) :=
  Measure.pi (fun _ : Fin k => C.measure)

noncomputable def failure {Ω T : Type} [MeasurableSpace Ω] [Fintype T] {n k : ℕ}
    (C : Coupling (Ω := Ω) n) (topology : T → Quartet n → Split)
    (target : T) (candidates : (Fin k → Ω) → Finset T)
    (rootChoice : (xs : Fin k → Ω) → (i : Fin k) → Option (Edge (C.family (xs i)).tree))
    (xs : Fin k → Ω) : Prop := by
  classical
  exact target ∉ candidates xs ∨ ∃ B ∈ candidates xs, B ≠ target ∧
    (∑ i : Fin k, ∑ Q : Quartet n,
      score ((C.family (xs i)).withRoot (rootChoice xs i)) Q (topology target Q)) ≤
    (∑ i : Fin k, ∑ Q : Quartet n,
      score ((C.family (xs i)).withRoot (rootChoice xs i)) Q (topology B Q))

end SmallLoss

namespace SmallLossChallenge

open SmallLoss MeasureTheory

theorem loss_free_root_minimum {v n : ℕ} {G : GeneTree v n} (tree : IsBinaryTree G)
    (original : Edge G) (lossFree : LossFreeSets original) :
    RootMinimum original ∧ ∀ chosen : Edge G, RootMinimum chosen →
      (∀ u : Fin v, persistCost original u = 0 ↔ persistCost chosen u = 0) ∧
      ∀ trip : Fin 3 ↪ Fin v, (∀ i, (G.label (trip i)).isSome) →
        (SpeciationTriple original trip ↔ SpeciationTriple chosen trip) := by
  sorry

theorem expected_quartet_margin {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (fourSpecies : 4 ≤ n) (C : Coupling (Ω := Ω) n) (R : Rates)
    (laws : CouplingLaws C R) (S : Quartet n → Split) (obs : ExactGeneObservations C S)
    (Q : Quartet n) (alt : Split) (different : alt ≠ S Q) :
    delta n R ≤ (∫ x, margin (C.family x) S Q alt ∂C.measure) ∧
      (∫ x, (margin (C.family x) S Q alt)^2 ∂C.measure) ≤ secondBound n R := by
  sorry

theorem failure_probability {Ω T : Type} [MeasurableSpace Ω] [Fintype T] {n k : ℕ}
    (fourSpecies : 4 ≤ n) (C : Coupling (Ω := Ω) n) (R : Rates)
    (laws : CouplingLaws C R) (topology : T → Quartet n → Split)
    (distinguishes : Function.Injective topology) (target : T)
    (obs : ExactGeneObservations C (topology target))
    (candidates : (Fin k → Ω) → Finset T)
    (rootChoice : (xs : Fin k → Ω) → (i : Fin k) → Option (Edge (C.family (xs i)).tree))
    (minimizes : ∀ xs i, AllowedRoot (C.family (xs i)) (rootChoice xs i))
    (containsOnEventFree : ∀ xs, (∃ i, (C.family (xs i)).eventFree) → target ∈ candidates xs)
    (measurable : MeasurableSet {xs | failure C topology target candidates rootChoice xs})
    (positiveK : 0 < k) (positiveGap : 0 < delta n R) :
    ((iidSamples C k) {xs | failure C topology target candidates rootChoice xs}).toReal ≤
      (1 - eventFreeProbability R)^k + secondBound n R / ((k : ℝ) * (delta n R)^2) := by
  sorry

theorem unrestricted_failure_probability {Ω T : Type} [MeasurableSpace Ω] [Fintype T] {n k : ℕ}
    (fourSpecies : 4 ≤ n) (C : Coupling (Ω := Ω) n) (R : Rates)
    (laws : CouplingLaws C R) (topology : T → Quartet n → Split)
    (distinguishes : Function.Injective topology) (target : T)
    (obs : ExactGeneObservations C (topology target))
    (rootChoice : (xs : Fin k → Ω) → (i : Fin k) → Option (Edge (C.family (xs i)).tree))
    (minimizes : ∀ xs i, AllowedRoot (C.family (xs i)) (rootChoice xs i))
    (measurable : MeasurableSet
      {xs | failure C topology target (fun _ => Finset.univ) rootChoice xs})
    (positiveK : 0 < k) (positiveGap : 0 < delta n R) :
    ((iidSamples C k) {xs | failure C topology target (fun _ => Finset.univ) rootChoice xs}).toReal ≤
      secondBound n R / ((k : ℝ) * (delta n R)^2) := by
  sorry

theorem small_loss_interval (n : ℕ) (R : Rates) :
    ∃ positiveThreshold : ℝ, 0 < positiveThreshold ∧
      ∀ μ : ℝ, 0 ≤ μ → μ < positiveThreshold → 0 < delta n { R with loss := μ } := by
  sorry

end SmallLossChallenge
