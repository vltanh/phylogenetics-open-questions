import Mathlib

namespace InformedBlockPriors

abbrev Counts (α : Type) := α → ℕ
abbrev Likelihood (α : Type) := α → ℚ

def rising (x : ℚ) (n : ℕ) : ℚ :=
  ∏ k ∈ Finset.range n, (x + (k : ℚ))

def countTotal {α : Type} [Fintype α] (c : Counts α) : ℕ :=
  ∑ z, c z

def moment {α : Type} [Fintype α] (shape : α → ℚ) (c : Counts α) : ℚ :=
  (∏ z, rising (shape z) (c z)) / rising (∑ z, shape z) (countTotal c)

def increment {α : Type} [DecidableEq α] (c : Counts α) (z u : α) : ℕ :=
  if z = u then c u + 1 else c u

def decrement {α : Type} [DecidableEq α] (c : Counts α) (z u : α) : ℕ :=
  if z = u then c u - 1 else c u

def countSum {α : Type} [DecidableEq α] (classes : List α) : Counts α :=
  classes.foldl increment (fun _ => 0)

def coefficient {α : Type} [Fintype α] [DecidableEq α] :
    List (Likelihood α) → Counts α → ℚ
  | [], c => if countTotal c = 0 then 1 else 0
  | ell :: rest, c =>
    ∑ z, if c z > 0 then ell z * coefficient rest (decrement c z) else 0

noncomputable def explicitAssignments {α : Type} [Fintype α] [DecidableEq α] :
    List (Likelihood α) → List (List α × ℚ)
  | [] => [([], 1)]
  | ell :: rest =>
    (Finset.univ : Finset α).toList.flatMap (fun z =>
      (explicitAssignments rest).map (fun (labels, mass) => (z :: labels, ell z * mass)))

noncomputable def directCoefficient {α : Type} [Fintype α] [DecidableEq α] (training : List (Likelihood α))
    (c : Counts α) : ℚ :=
  ((explicitAssignments training).map (fun (labels, mass) =>
    if countSum labels = c then mass else 0)).sum

def weightedCount {α : Type} [Fintype α] [DecidableEq α]
    (shape : α → ℚ) (training : List (Likelihood α)) (c : α → Fin (training.length + 1)) : ℚ :=
  coefficient training (fun z => (c z).val) * moment shape (fun z => (c z).val)

def predictivePrior {α : Type} [Fintype α] [DecidableEq α] (shape : α → ℚ)
    (training : List (Likelihood α)) (z : α) : ℚ :=
  (∑ c : α → Fin (training.length + 1),
      weightedCount shape training c * (shape z + ((c z).val : ℚ))) /
    (((∑ u, shape u) + training.length) * ∑ c : α → Fin (training.length + 1),
      weightedCount shape training c)

noncomputable def assignmentPrior {α : Type} [Fintype α] [DecidableEq α] (shape : α → ℚ)
    (training : List (Likelihood α)) (z : α) : ℚ :=
  ((explicitAssignments training).map (fun (labels, mass) =>
    mass * moment shape (increment (countSum labels) z))).sum /
  ((explicitAssignments training).map (fun (labels, mass) =>
    mass * moment shape (countSum labels))).sum

def oneHot {α : Type} [DecidableEq α] (label : α) : Likelihood α :=
  fun x => if x = label then 1 else 0

def liftBlocks {κ ψ : Type} [DecidableEq κ] (cases : List (κ × Likelihood ψ)) :
    List (Likelihood (κ × ψ)) :=
  cases.map (fun (k, ell) => fun z => if z.1 = k then ell z.2 else 0)

def inBlock {κ ψ : Type} [DecidableEq κ] (cases : List (κ × Likelihood ψ)) (k : κ) :
    List (Likelihood ψ) :=
  cases.filterMap (fun (b, ell) => if b = k then some ell else none)

def blockwisePrior {κ ψ : Type} [Fintype κ] [DecidableEq κ] [Fintype ψ] [DecidableEq ψ]
    (shape : κ × ψ → ℚ) (cases : List (κ × Likelihood ψ)) (k : κ) (m : ψ) : ℚ :=
  let localCases := inBlock cases k
  let localShape := fun x => shape (k,x)
  ((∑ x, localShape x) + localCases.length) / ((∑ z, shape z) + cases.length) *
    predictivePrior localShape localCases m

def binaryValue (x : Bool) : ℚ :=
  if x then 1 else 0

def brierRisk {α : Type} [Fintype α] (law : α → ℚ) (event : α → Bool) (forecast : ℚ) : ℚ :=
  ∑ a, law a * (binaryValue (event a) - forecast)^2

def eventProbability {α : Type} [Fintype α] (law : α → ℚ) (event : α → Bool) : ℚ :=
  ∑ a, law a * binaryValue (event a)

def decisionRisk {α : Type} [Fintype α] [DecidableEq α] (law : α → ℚ) (decision : α) : ℚ :=
  ∑ a, if a = decision then 0 else law a

abbrev Class := Bool × Bool
abbrev Observation := (Fin 2 → Bool) × (Fin 2 → Bool)
abbrev MatchCell := Fin 2 × Fin 2

def fixtureMatching (a : Fin 6) : List MatchCell :=
  match a.val with
  | 0 => []
  | 1 => [(0,0)]
  | 2 => [(0,0), (1,1)]
  | 3 => [(0,1)]
  | 4 => [(1,0)]
  | _ => [(1,1)]

def fixtureClassLaw (z : Class) (x : Observation) (a : Fin 6) : ℚ :=
  let η : ℚ := if z.2 then 3/4 else 1/4
  let A := fixtureMatching a
  if z.1 = !(A.isEmpty) then
    (1/16 : ℚ) * (if z.1 then 1/5 else 1) *
      (A.map (fun (i,j) => if x.1 i = x.2 j then 1 + η else 1 - η)).prod
  else 0

def fixtureJoint (prior : Class → ℚ) (x : Observation) (a : Fin 6) : ℚ :=
  ∑ z, prior z * fixtureClassLaw z x a

def fixturePosterior (prior : Class → ℚ) (x : Observation) (a : Fin 6) : ℚ :=
  fixtureJoint prior x a / ∑ b, fixtureJoint prior x b

def fixtureMode (prior : Class → ℚ) (x : Observation) : Fin 6 :=
  (List.finRange 6).foldl (fun a b =>
    if fixtureJoint prior x a < fixtureJoint prior x b then b else a) 0

def fixturePairs (prior : Class → ℚ) (x : Observation) (e : MatchCell) : ℚ :=
  eventProbability (fixturePosterior prior x) (fun a => decide (e ∈ fixtureMatching a))

def fixtureTraining : List (Likelihood Class) :=
  [(oneHot (true, false)), oneHot (true, true), oneHot (true, true), oneHot (true, true)]

def fixtureLearned : Class → ℚ :=
  predictivePrior (fun _ => 1) fixtureTraining

def fixtureUniform : Class → ℚ := fun _ => 1/4

def fixtureDiscreteRisk (inference : Class → ℚ) : ℚ :=
  ∑ x : Observation, decisionRisk (fixtureJoint fixtureLearned x) (fixtureMode inference x)

def fixtureBrierRisk (inference : Class → ℚ) : ℚ :=
  ∑ x : Observation, ∑ e : MatchCell, brierRisk (fixtureJoint fixtureLearned x)
    (fun a => decide (e ∈ fixtureMatching a)) (fixturePairs inference x e)

end InformedBlockPriors

namespace InformedBlockPriorsChallenge

open InformedBlockPriors

theorem count_recurrence_exact {α : Type} [Fintype α] [DecidableEq α]
    (training : List (Likelihood α)) (c : Counts α) :
    coefficient training c = directCoefficient training c := by
  sorry

theorem dirichlet_moment_shift {α : Type} [Fintype α] [DecidableEq α]
    (shape : α → ℚ) (hShape : ∀ z, 0 < shape z) (c : Counts α) (z : α) :
    moment shape (increment c z) =
      moment shape c * (shape z + (c z : ℚ)) / ((∑ u, shape u) + countTotal c) := by
  sorry

theorem training_predictive_exact {α : Type} [Fintype α] [DecidableEq α]
    (shape : α → ℚ) (hShape : ∀ z, 0 < shape z)
    (training : List (Likelihood α))
    (hLikelihood : ∀ ell ∈ training, (∀ u, 0 ≤ ell u) ∧ ∃ u, 0 < ell u) (z : α) :
    predictivePrior shape training z = assignmentPrior shape training z := by
  sorry

theorem observed_classes_shrink {α : Type} [Fintype α] [DecidableEq α]
    (shape : α → ℚ) (hShape : ∀ z, 0 < shape z) (training : List α) (z : α) :
    predictivePrior shape (training.map oneHot) z =
      (shape z + (countSum training z : ℚ)) / ((∑ u, shape u) + training.length) := by
  sorry

theorem observed_blocks_factor {κ ψ : Type} [Fintype κ] [DecidableEq κ] [Fintype ψ] [DecidableEq ψ]
    (shape : κ × ψ → ℚ) (hShape : ∀ z, 0 < shape z)
    (training : List (κ × Likelihood ψ))
    (hLikelihood : ∀ z ∈ training, (∀ m, 0 ≤ z.2 m) ∧ ∃ m, 0 < z.2 m) (k : κ) (m : ψ) :
    predictivePrior shape (liftBlocks training) (k,m) = blockwisePrior shape training k m := by
  sorry

theorem conditional_brier_identity {α : Type} [Fintype α]
    (law : α → ℚ) (hTotal : ∑ a, law a = 1) (event : α → Bool) (q : ℚ) :
    brierRisk law event q - brierRisk law event (eventProbability law event) =
      (q - eventProbability law event)^2 := by
  sorry

theorem conditional_decision_identity {α : Type} [Fintype α] [DecidableEq α]
    (law : α → ℚ) (informed alternate : α) :
    decisionRisk law alternate - decisionRisk law informed = law informed - law alternate := by
  sorry

theorem fixture_strict_improvements :
    (fixtureDiscreteRisk fixtureLearned = 917/1280) ∧
    fixtureDiscreteRisk fixtureLearned < fixtureDiscreteRisk fixtureUniform ∧
    fixtureBrierRisk fixtureLearned < fixtureBrierRisk fixtureUniform ∧
    ∀ z : InformedBlockPriors.Class, fixtureDiscreteRisk fixtureLearned < fixtureDiscreteRisk (oneHot z) ∧
      fixtureBrierRisk fixtureLearned < fixtureBrierRisk (oneHot z) := by
  sorry

end InformedBlockPriorsChallenge
