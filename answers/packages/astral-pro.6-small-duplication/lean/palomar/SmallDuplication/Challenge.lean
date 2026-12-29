module
public import Mathlib

@[expose] public noncomputable section

/-!
# ASTRAL-Pro consistency at small duplication rates

The score uses Algorithm 1's minimizing roots and the quartet classes in
Zhang et al., Definitions 2–6. The six statements encode the pointwise
bound, its moments, the expected score margin, both finite-sample results
and the explicit sufficient interval. Rates use duration units. Internal
quartet lengths use coalescent units.

The stochastic laws in the signatures summarize the independent loss-marking
coupling, the Yule moments and the ordinary MSC on each no-birth locus.
The MSC quartet probabilities are from Allman, Degnan and Rhodes (2011),
Section 4.1. The restricted statement takes Algorithm 2's preservation of
complete matching inputs as a named hypothesis.
-/

-- BEGIN SHARED DEFINITIONS
open scoped BigOperators
open MeasureTheory

namespace SmallDuplication

-- Apache-2.0 gene-tree, rooting and quartet definitions adapted from commit ebb4d6cd5e66b9a3b15ae9e78ff889cd0d2749df.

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

-- One increasing ordering for each four-species set.
def Quartet (n : ℕ) := {q : Fin 4 ↪ Fin n // StrictMono (fun i => q i)}

instance {n : ℕ} : CoeFun (Quartet n) (fun _ => Fin 4 → Fin n) :=
  ⟨fun q => q.val⟩

noncomputable instance {n : ℕ} : Fintype (Quartet n) := by
  classical
  unfold Quartet
  infer_instance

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

/-- A realized family in the coupled construction. Small families have no
    rootable edge if their observed leaf count is zero or one. -/
structure Family (n : ℕ) where
  vertices : ℕ
  tree : GeneTree vertices n
  pureCount : Fin n → ℕ
  proposalBirth : Bool
  lossMark : Bool

noncomputable def leafCount {n : ℕ} (F : Family n) : ℕ := by
  classical
  exact (Finset.univ.filter fun v => (F.tree.label v).isSome).card

def pureCount {n : ℕ} (F : Family n) : ℕ := ∑ x, F.pureCount x

def AllowedRoot {n : ℕ} (F : Family n) (r : Option (Edge F.tree)) : Prop :=
  match r with
  | none => leafCount F ≤ 1
  | some e => IsBinaryTree F.tree ∧ RootMinimum e

noncomputable def score {n : ℕ} (F : Family n) (r : Option (Edge F.tree))
    (Q : Quartet n) (s : Split) : ℝ :=
  match r with
  | none => 0
  | some e => (classes e Q s).card

noncomputable def margin {n : ℕ} (F : Family n) (r : Option (Edge F.tree))
    (S : Quartet n → Split) (Q : Quartet n) (alt : Split) : ℝ :=
  score F r Q (S Q) - score F r Q alt

def FamilyDisplays {n : ℕ} (F : Family n) (Q : Quartet n) (s : Split) : Prop :=
  ∃ q : Fin 4 → Fin F.vertices,
    (∀ i, F.tree.label (q i) = some (Q i)) ∧ Displays F.tree q s

def CompleteSingleCopy {n : ℕ} (F : Family n) : Prop :=
  ∀ x : Fin n, ∃! u : Fin F.vertices, F.tree.label u = some x

structure Distances (n : ℕ) where
  total : ℝ
  path : Fin n → ℝ
  height : ℝ
  unionPath : Quartet n → ℝ
  internalCoal : Quartet n → ℝ

structure Rates where
  duplication : ℝ
  loss : ℝ

noncomputable def signal {n : ℕ} (D : Distances n) (R : Rates) (Q : Quartet n) : ℝ :=
  Real.exp (-R.loss * D.unionPath Q) * (1 - Real.exp (-D.internalCoal Q))

noncomputable def minSignal {n : ℕ} (D : Distances n) (R : Rates) : ℝ :=
  sInf (Set.range (signal D R))

noncomputable def delta {n : ℕ} (D : Distances n) (R : Rates) : ℝ :=
  ((n : ℝ) + minSignal D R) * Real.exp (-R.duplication * D.total) -
    ∑ x : Fin n, Real.exp (R.duplication * D.path x)

noncomputable def secondBound {n : ℕ} (D : Distances n) (R : Rates) : ℝ :=
  2 * (n : ℝ)^2 * Real.exp (2 * R.duplication * D.height)

noncomputable def rateLimit {n : ℕ} (D : Distances n) (R : Rates) : ℝ :=
  Real.log (1 + minSignal D R / n) / (D.total + D.height)

noncomputable def mscProbability {n : ℕ} (D : Distances n) (S : Quartet n → Split)
    (Q : Quartet n) (b : Split) : ℝ :=
  if b = S Q then 1 - (2/3) * Real.exp (-D.internalCoal Q)
  else (1/3) * Real.exp (-D.internalCoal Q)

structure CoupledDLCoal {Ω : Type} [MeasurableSpace Ω] (n : ℕ) where
  law : Measure Ω
  family : Ω → Family n
  mscMatch : ℝ

def nonemptyOutcomes {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) : Set Ω :=
  {ω | 0 < leafCount (C.family ω)}

def completeMatch {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) (S : Quartet n → Split) : Set Ω :=
  {ω | (C.family ω).proposalBirth = false ∧ (C.family ω).lossMark = false ∧
    CompleteSingleCopy (C.family ω) ∧ ∀ Q, FamilyDisplays (C.family ω) Q (S Q)}

noncomputable def witnessProbability {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) (D : Distances n) (R : Rates) : ℝ :=
  Real.exp (-(R.duplication + R.loss) * D.total) * C.mscMatch

/-- The stochastic facts established for the DLCoal coupling in the paper.
    The bridge from continuous-time birth, loss and coalescent histories is
    an unfinished formalization step. The MSC joint law is stated before
    forming any margins or taking inferential limits. -/
structure DLCoalLaws {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) (S : Quartet n → Split)
    (D : Distances n) (R : Rates) : Prop where
  isProbability : IsProbabilityMeasure C.law
  nonempty_measurable : MeasurableSet (nonemptyOutcomes C)
  complete_measurable : MeasurableSet (completeMatch C S)
  birth_measurable : MeasurableSet {ω | (C.family ω).proposalBirth = false}
  quartet_measurable : ∀ Q b,
    MeasurableSet {ω | (C.family ω).proposalBirth = false ∧ FamilyDisplays (C.family ω) Q b}
  copy_integrable : ∀ x, Integrable (fun ω => ((C.family ω).pureCount x : ℝ)) C.law
  copy_square_integrable : ∀ x, Integrable (fun ω => ((C.family ω).pureCount x : ℝ)^2) C.law
  obs_valid : ∀ ω, 2 ≤ leafCount (C.family ω) → IsBinaryTree (C.family ω).tree
  leafCount_le : ∀ ω, leafCount (C.family ω) ≤ pureCount (C.family ω)
  no_birth_single : ∀ ω, (C.family ω).proposalBirth = false →
    ∀ u v x, (C.family ω).tree.label u = some x →
      (C.family ω).tree.label v = some x → u = v
  no_birth_count : ∀ ω, (C.family ω).proposalBirth = false →
    ∀ x, (C.family ω).pureCount x = 1
  no_birth_probability :
    (C.law {ω | (C.family ω).proposalBirth = false}).toReal =
      Real.exp (-R.duplication * D.total)
  pure_mean : ∀ x, (∫ ω, ((C.family ω).pureCount x : ℝ) ∂C.law) =
    Real.exp (R.duplication * D.path x)
  pure_second : ∀ x, (∫ ω, ((C.family ω).pureCount x : ℝ)^2 ∂C.law) =
    2 * Real.exp (2 * R.duplication * D.path x) - Real.exp (R.duplication * D.path x)
  no_birth_quartet : ∀ Q b,
    (C.law {ω | (C.family ω).proposalBirth = false ∧
      FamilyDisplays (C.family ω) Q b}).toReal =
      Real.exp (-R.duplication * D.total) * Real.exp (-R.loss * D.unionPath Q) *
        mscProbability D S Q b
  positive_match : 0 < C.mscMatch
  probability_match : (C.law (completeMatch C S)).toReal = witnessProbability C D R

structure ValidParameters {n : ℕ} (D : Distances n) (R : Rates) : Prop where
  quartets_exist : 4 ≤ n
  duplication_nonneg : 0 ≤ R.duplication
  loss_nonneg : 0 ≤ R.loss
  total_nonneg : 0 ≤ D.total
  positive_total_height : 0 < D.total + D.height
  path_bounds : ∀ x, 0 ≤ D.path x ∧ D.path x ≤ D.height
  union_nonneg : ∀ Q, 0 ≤ D.unionPath Q
  internal_positive : ∀ Q, 0 < D.internalCoal Q

noncomputable def lowerMargin {n : ℕ} (F : Family n) (S : Quartet n → Split)
    (Q : Quartet n) (b : Split) : ℝ := by
  classical
  exact if F.proposalBirth then
    if 0 < leafCount F then -(pureCount F : ℝ) else 0
  else (if FamilyDisplays F Q (S Q) then 1 else 0) -
       (if FamilyDisplays F Q b then 1 else 0)

/-- Independent families, using the indicated sampling scheme. -/
noncomputable def independentFamilies {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) (keepOnlyNonempty : Bool) (k : ℕ) :
    Measure (Fin k → Ω) :=
  Measure.pi fun _ : Fin k => if keepOnlyNonempty then
    (C.law (nonemptyOutcomes C))⁻¹ • C.law.restrict (nonemptyOutcomes C)
    else C.law

/-- Failure for at least one choice of minimizing roots. Finite candidate
    topology sets are encoded by their quartet systems. -/
def Failure {Ω T : Type} [MeasurableSpace Ω] {n k : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) (topology : T → Quartet n → Split)
    (target : T) (candidates : (Fin k → Ω) → Set T) (xs : Fin k → Ω) : Prop :=
  target ∉ candidates xs ∨ ∃ t ∈ candidates xs, t ≠ target ∧
    ∃ (roots : (i : Fin k) → Option (Edge (C.family (xs i)).tree)),
      (∀ i, AllowedRoot (C.family (xs i)) (roots i)) ∧
      (∑ i : Fin k, ∑ Q : Quartet n,
        score (C.family (xs i)) (roots i) Q (topology target Q)) ≤
      (∑ i : Fin k, ∑ Q : Quartet n,
        score (C.family (xs i)) (roots i) Q (topology t Q))

noncomputable def failureBound {n : ℕ} (D : Distances n) (R : Rates) (k : ℕ) : ℝ :=
  2 * (n.choose 4 : ℝ) * secondBound D R / ((k : ℝ) * delta D R ^ 2)


structure CalendarPaths (n : ℕ) where
  path : Fin n → List ℝ
  positive : ∀ x, ∀ t ∈ path x, 0 < t

def poissonGapDecay (r gamma t : ℝ) : ℝ :=
  let c := r + gamma
  let a := 1 - Real.exp (-c * t)
  Real.exp (-c * t) + 2 * r * a / c + r^2 * (t / c - a / c^2)

def physicalCopyMean {n : ℕ} (D : Distances n) (R : Rates) : ℝ :=
  ∑ x, Real.exp (R.duplication * D.path x)

def pathGapBound {n : ℕ} (D : Distances n) (R : Rates) (P : CalendarPaths n)
    (gamma : ℝ) : ℝ :=
  ∑ x, Real.exp (R.duplication * D.path x) *
    ((P.path x).map (poissonGapDecay (2 * R.duplication) gamma)).sum

def fastMargin {n : ℕ} (D : Distances n) (R : Rates) (P : CalendarPaths n)
    (gamma : ℝ) : ℝ :=
  let b := physicalCopyMean D R
  let M := secondBound D R
  1 - R.loss * D.height * (M + b) -
    Real.sqrt ((M + 2 * b + 1) * pathGapBound D R P gamma)

def fastFailureBound {n : ℕ} (D : Distances n) (R : Rates) (P : CalendarPaths n)
    (gamma : ℝ) (k : ℕ) : ℝ :=
  secondBound D R / ((k : ℝ) * fastMargin D R P gamma ^ 2)

def lossEvent {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) : Set Ω :=
  {w | (C.family w).lossMark = true}

def copiesPlusOne {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) (w : Ω) : ℝ :=
  (pureCount (C.family w) : ℝ) + 1

def fastLowerMargin {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) (unsorted : Set Ω) (w : Ω) : ℝ := by
  classical
  exact if w ∉ lossEvent C ∪ unsorted then 1
    else if w ∈ nonemptyOutcomes C then -(pureCount (C.family w) : ℝ) else 0

/-- The bridge from realized locus histories and conditional coalescence.
The continuous-time law and the loss-free combinatorial bridge remain draft work. -/
structure LowILSLaws {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) (S : Quartet n → Split)
    (D : Distances n) (R : Rates) (P : CalendarPaths n) (gamma : ℝ) where
  unsorted : Set Ω
  gapSum : Ω → ℝ
  measurable_loss : MeasurableSet (lossEvent C)
  measurable_unsorted : MeasurableSet unsorted
  gap_nonneg : ∀ w, 0 ≤ gapSum w
  gap_integrable : Integrable gapSum C.law
  spine_expectation : (∫ w, gapSum w ∂C.law) ≤ pathGapBound D R P gamma
  loss_exposure :
    (∫ w in lossEvent C, copiesPlusOne C w ∂C.law) ≤
      R.loss * D.height * (secondBound D R + physicalCopyMean D R)
  sorting_condition :
    (∫ w in unsorted \ lossEvent C, copiesPlusOne C w ∂C.law) ≤
      ∫ w, copiesPlusOne C w * min 1 (gapSum w) ∂C.law
  sorted_nonempty : ∀ w, w ∉ lossEvent C ∪ unsorted → w ∈ nonemptyOutcomes C
  sorted_margin : ∀ w, w ∉ lossEvent C ∪ unsorted →
    ∀ (Q : Quartet n) (b : Split), b ≠ S Q →
    ∀ r : Option (Edge (C.family w).tree), AllowedRoot (C.family w) r →
      1 ≤ margin (C.family w) r S Q b

end SmallDuplication
-- END SHARED DEFINITIONS

open scoped BigOperators
open MeasureTheory
open SmallDuplication

namespace SmallDuplicationChallenge

/-- The deterministically capped contribution before any ties are decided. -/
theorem pointwise_lower_margin {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) (S : Quartet n → Split)
    (D : Distances n) (R : Rates) (h : DLCoalLaws C S D R)
    (ω : Ω) (r : Option (Edge (C.family ω).tree)) (hr : AllowedRoot (C.family ω) r)
    (Q : Quartet n) (b : Split) (hb : b ≠ S Q) :
    lowerMargin (C.family ω) S Q b ≤ margin (C.family ω) r S Q b := by
  sorry

/-- The lower score has the mean and second moment used by Chebyshev's inequality. -/
theorem lower_margin_moments {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) (S : Quartet n → Split)
    (D : Distances n) (R : Rates) (h : DLCoalLaws C S D R) (hp : ValidParameters D R)
    (Q : Quartet n) (b : Split) (hb : b ≠ S Q) :
    Integrable (fun ω => lowerMargin (C.family ω) S Q b) C.law ∧
    Integrable (fun ω => (lowerMargin (C.family ω) S Q b)^2) C.law ∧
    delta D R ≤ (∫ ω, lowerMargin (C.family ω) S Q b ∂C.law) ∧
    (∫ ω, (lowerMargin (C.family ω) S Q b)^2 ∂C.law) ≤ secondBound D R := by
  sorry

/-- The expected quartet-margin claim in Theorem 1. -/
theorem expected_quartet_margin {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) (S : Quartet n → Split)
    (D : Distances n) (R : Rates) (h : DLCoalLaws C S D R) (hp : ValidParameters D R)
    (Q : Quartet n) (b : Split) (hb : b ≠ S Q)
    (r : (ω : Ω) → Option (Edge (C.family ω).tree))
    (hr : ∀ ω, AllowedRoot (C.family ω) (r ω))
    (hm : Integrable (fun ω => margin (C.family ω) (r ω) S Q b) C.law) :
    delta D R ≤ (∫ ω, margin (C.family ω) (r ω) S Q b ∂C.law) := by
  sorry

/-- The finite-sample bound is uniform across all minimizing roots.
    The same bound holds with or without conditioning on nonemptiness. -/
theorem unrestricted_failure_probability {Ω T : Type} [MeasurableSpace Ω] [Fintype T]
    {n k : ℕ} (C : CoupledDLCoal (Ω := Ω) n) (topology : T → Quartet n → Split)
    (target : T) (hinj : Function.Injective topology)
    (D : Distances n) (R : Rates) (h : DLCoalLaws C (topology target) D R)
    (hp : ValidParameters D R) (hk : 0 < k) (hδ : 0 < delta D R)
    (keepOnlyNonempty : Bool) :
    (independentFamilies C keepOnlyNonempty k
      {xs | Failure C topology target (fun _ => Set.univ) xs}).toReal ≤
      failureBound D R k := by
  sorry

/-- The additional term applies to candidate rules retaining the complete
    matching inputs, including the paper's supplementary Algorithm 2. -/
theorem restricted_failure_probability {Ω T : Type} [MeasurableSpace Ω] [Fintype T]
    {n k : ℕ} (C : CoupledDLCoal (Ω := Ω) n) (topology : T → Quartet n → Split)
    (target : T) (hinj : Function.Injective topology)
    (D : Distances n) (R : Rates) (h : DLCoalLaws C (topology target) D R)
    (hp : ValidParameters D R) (hk : 0 < k) (hδ : 0 < delta D R)
    (keepOnlyNonempty : Bool) (candidates : (Fin k → Ω) → Set T)
    (hretains : ∀ xs, (∃ i, xs i ∈ completeMatch C (topology target)) →
      target ∈ candidates xs) :
    (independentFamilies C keepOnlyNonempty k
      {xs | Failure C topology target candidates xs}).toReal ≤
      failureBound D R k + (1 - witnessProbability C D R)^k := by
  sorry

/-- The explicit sufficient duplication-rate interval is nonempty. -/
theorem positive_duplication_interval {n : ℕ} (D : Distances n) (R : Rates)
    (hp : ValidParameters D R) :
    0 < rateLimit D R ∧ (R.duplication < rateLimit D R → 0 < delta D R) := by
  sorry

/-- Conditioning on every complete daughter coalescence preserves the
unconditioned lower bound on complete locus sorting. -/
theorem complete_sorting_conditioning {Ω : Type} [MeasurableSpace Ω]
    (law : Measure Ω) [IsProbabilityMeasure law] (sorted daughterBounds : Set Ω)
    (hSorted : MeasurableSet sorted) (hBounds : MeasurableSet daughterBounds)
    (hImplies : sorted ⊆ daughterBounds) (hPositive : 0 < (law daughterBounds).toReal)
    {r : ℕ} (integrated : Fin r → ℝ) (hIntegrated : ∀ i, 0 ≤ integrated i)
    (hProduct : (law sorted).toReal = ∏ i, (1 - Real.exp (-integrated i))) :
    1 - (law (sorted ∩ daughterBounds)).toReal / (law daughterBounds).toReal ≤
      min 1 (∑ i, Real.exp (-integrated i)) := by
  sorry

/-- Poisson gap contributions from no arrival, the two boundaries and
successive interior arrivals on a physical interval. -/
theorem poisson_gap_expectation (r gamma t : ℝ) (hr : 0 ≤ r) (hg : 0 < gamma)
    (ht : 0 < t) :
    poissonGapDecay r gamma t =
      Real.exp (-(r + gamma) * t) +
      2 * r * (∫ u in (0 : ℝ)..t, Real.exp (-(r + gamma) * u)) +
      r^2 * (∫ u in (0 : ℝ)..t, (t - u) * Real.exp (-(r + gamma) * u)) := by
  sorry

theorem low_ils_margin_moments {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) (S : Quartet n → Split) (D : Distances n)
    (R : Rates) (P : CalendarPaths n) (gamma : ℝ)
    (h : DLCoalLaws C S D R) (hp : ValidParameters D R) (hg : 0 < gamma)
    (low : LowILSLaws C S D R P gamma) :
    (∀ w (Q : Quartet n) (b : Split), b ≠ S Q →
      ∀ r : Option (Edge (C.family w).tree), AllowedRoot (C.family w) r →
        fastLowerMargin C low.unsorted w ≤ margin (C.family w) r S Q b) ∧
    fastMargin D R P gamma ≤ (∫ w, fastLowerMargin C low.unsorted w ∂C.law) ∧
    (∫ w, (fastLowerMargin C low.unsorted w)^2 ∂C.law) ≤ secondBound D R := by
  sorry

theorem low_ils_region_nonempty {n : ℕ} (D : Distances n) (R : Rates)
    (P : CalendarPaths n) (hp : ValidParameters D R)
    (hLoss : R.loss * D.height * (secondBound D R + physicalCopyMean D R) < 1) :
    ∃ gamma : ℝ, 0 < gamma ∧ 0 < fastMargin D R P gamma := by
  sorry

theorem low_ils_unrestricted_failure {Ω T : Type} [MeasurableSpace Ω] [Fintype T]
    {n k : ℕ} (C : CoupledDLCoal (Ω := Ω) n) (topology : T → Quartet n → Split)
    (target : T) (hinj : Function.Injective topology)
    (D : Distances n) (R : Rates) (P : CalendarPaths n) (gamma : ℝ)
    (h : DLCoalLaws C (topology target) D R) (hp : ValidParameters D R) (hg : 0 < gamma)
    (low : LowILSLaws C (topology target) D R P gamma) (hk : 0 < k)
    (hMargin : 0 < fastMargin D R P gamma) (keepOnlyNonempty : Bool) :
    (independentFamilies C keepOnlyNonempty k
      {xs | Failure C topology target (fun _ => Set.univ) xs}).toReal ≤
      fastFailureBound D R P gamma k := by
  sorry

theorem low_ils_restricted_failure {Ω T : Type} [MeasurableSpace Ω] [Fintype T]
    {n k : ℕ} (C : CoupledDLCoal (Ω := Ω) n) (topology : T → Quartet n → Split)
    (target : T) (hinj : Function.Injective topology)
    (D : Distances n) (R : Rates) (P : CalendarPaths n) (gamma : ℝ)
    (h : DLCoalLaws C (topology target) D R) (hp : ValidParameters D R) (hg : 0 < gamma)
    (low : LowILSLaws C (topology target) D R P gamma) (hk : 0 < k)
    (hMargin : 0 < fastMargin D R P gamma) (keepOnlyNonempty : Bool)
    (candidates : (Fin k → Ω) → Set T)
    (hretains : ∀ xs, (∃ i, xs i ∈ completeMatch C (topology target)) →
      target ∈ candidates xs) :
    (independentFamilies C keepOnlyNonempty k
      {xs | Failure C topology target candidates xs}).toReal ≤
      fastFailureBound D R P gamma k + (1 - witnessProbability C D R)^k := by
  sorry

end SmallDuplicationChallenge
