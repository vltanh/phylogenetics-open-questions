module

public import Mathlib.Tactic

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace AllRootMisfits

inductive Tree (α : Type*) where
  | leaf : α → Tree α
  | fork : Tree α → Tree α → Tree α
  deriving DecidableEq

def Tree.map {α β : Type*} (f : α → β) : Tree α → Tree β
  | .leaf a => .leaf (f a)
  | .fork l r => .fork (l.map f) (r.map f)

def leafCount {α : Type*} : Tree α → ℕ
  | .leaf _ => 1
  | .fork l r => leafCount l + leafCount r

def nodeCount {α : Type*} : Tree α → ℕ
  | .leaf _ => 1
  | .fork l r => nodeCount l + nodeCount r + 1

def leafStates {α : Type*} [DecidableEq α] : Tree α → Finset α
  | .leaf a => {a}
  | .fork l r => leafStates l ∪ leafStates r

def mismatch {α : Type*} [DecidableEq α] (a b : α) : ℕ := if a = b then 0 else 1

def miss {α : Type*} [DecidableEq α] (s : Finset α) (a : α) : ℕ :=
  if a ∈ s then 0 else 1

def mergeSet {α : Type*} [DecidableEq α] (s t : Finset α) : Finset α :=
  if (s ∩ t).Nonempty then s ∩ t else s ∪ t

def mergeExtra {α : Type*} [DecidableEq α] (s t : Finset α) : ℕ :=
  if (s ∩ t).Nonempty then 0 else 1

structure Summary (α : Type*) where
  score : ℕ
  states : Finset α
  deriving DecidableEq

def single {α : Type*} [DecidableEq α] (a : α) : Summary α := ⟨0, {a}⟩

def join {α : Type*} [DecidableEq α] (s t : Summary α) : Summary α :=
  ⟨s.score + t.score + mergeExtra s.states t.states, mergeSet s.states t.states⟩

def response {α : Type*} [DecidableEq α] (s : Summary α) (parent : α) : ℕ :=
  s.score + miss s.states parent

def fitch {α : Type*} [DecidableEq α] : Tree α → Summary α
  | .leaf a => single a
  | .fork l r => join (fitch l) (fitch r)

def Extension {α : Type*} : Tree α → Type _
  | .leaf _ => PUnit
  | .fork l r => α × Extension l × Extension r

/-- Actual changed-edge count, including the edge from the specified parent. -/
def boundaryCost {α : Type*} [DecidableEq α] :
    (t : Tree α) → Extension t → α → ℕ
  | .leaf a, _, parent => mismatch parent a
  | .fork l r, x, parent =>
      boundaryCost l x.2.1 x.1 + boundaryCost r x.2.2 x.1 + mismatch parent x.1

def rootState {α : Type*} : (t : Tree α) → Extension t → α
  | .leaf a, _ => a
  | .fork _ _, x => x.1

def internalCost {α : Type*} [DecidableEq α] : (t : Tree α) → Extension t → ℕ
  | .leaf _, _ => 0
  | .fork l r, x => boundaryCost l x.2.1 x.1 + boundaryCost r x.2.2 x.1

def stemCost {α : Type*} [DecidableEq α] (zero : α) (t : Tree α) : ℕ :=
  response (fitch t) zero

/-- Rootings at the boundary edge and then at every edge inside the first component. -/
def rootings {α : Type*} : Tree α → Tree α → List (Tree α)
  | .leaf a, outside => [.fork (.leaf a) outside]
  | .fork l r, outside =>
      .fork (.fork l r) outside ::
        (rootings l (.fork r outside) ++ rootings r (.fork l outside))

/-- The second occurrence of the distinguished edge is dropped. -/
def allRootings {α : Type*} (l r : Tree α) : List (Tree α) :=
  rootings l r ++ (rootings r l).tail

inductive Cache (α : Type*) where
  | leaf : α → Cache α
  | fork : Summary α → Cache α → Cache α → Cache α

def cachedSummary {α : Type*} [DecidableEq α] : Cache α → Summary α
  | .leaf a => single a
  | .fork s _ _ => s

def compileTree {α : Type*} [DecidableEq α] : Tree α → Cache α
  | .leaf a => .leaf a
  | .fork l r =>
      let a := compileTree l
      let b := compileTree r
      .fork (join (cachedSummary a) (cachedSummary b)) a b

def scan {α : Type*} [DecidableEq α] (zero : α) : Cache α → Summary α → List ℕ
  | .leaf a, out => [response (join (single a) out) zero]
  | .fork s l r, out =>
      response (join s out) zero ::
        (scan zero l (join (cachedSummary r) out) ++
         scan zero r (join (cachedSummary l) out))

def allScores {α : Type*} [DecidableEq α] (zero : α) (l r : Tree α) : List ℕ :=
  let a := compileTree l
  let b := compileTree r
  scan zero a (cachedSummary b) ++ (scan zero b (cachedSummary a)).tail

def buildWork {α : Type*} : Tree α → ℕ
  | .leaf _ => 0
  | .fork l r => 1 + buildWork l + buildWork r

def scanWork {α : Type*} : Tree α → ℕ
  | .leaf _ => 1
  | .fork l r => 3 + scanWork l + scanWork r

def totalWork {α : Type*} (l r : Tree α) : ℕ :=
  buildWork l + buildWork r + scanWork l + scanWork r

/-- Exact cost when this one character may choose its own root. -/
def pairLower {α : Type*} [DecidableEq α] (zero : α) (t : Tree α) : ℕ :=
  (fitch t).score + miss (leafStates t) zero

/-- The residual 0/1 root penalty after paying the exact individual-root minimum. -/
def flexiblePenalty {α : Type*} [DecidableEq α] (zero : α) (t : Tree α) : ℕ :=
  if zero ∈ leafStates t then miss (fitch t).states zero else 0

open scoped BigOperators

def Feasible {I J : Type*} [Fintype I] [Fintype J]
    (supply : I → ℕ) (demand : J → ℕ) (x : I → J → ℕ) : Prop :=
  (∀ i, ∑ j, x i j = supply i) ∧ (∀ j, ∑ i, x i j = demand j)

def objective {I J : Type*} [Fintype I] [Fintype J]
    (cost : I → J → ℕ) (x : I → J → ℕ) : ℕ := ∑ i, ∑ j, x i j * cost i j

def Optimal {I J : Type*} [Fintype I] [Fintype J]
    (supply : I → ℕ) (demand : J → ℕ) (cost : I → J → ℕ)
    (x : I → J → ℕ) : Prop :=
  Feasible supply demand x ∧
    ∀ y, Feasible supply demand y → objective cost x ≤ objective cost y

def dualValue {I J : Type*} [Fintype I] [Fintype J]
    (supply : I → ℕ) (demand : J → ℕ) (u : I → ℤ) (v : J → ℤ) : ℤ :=
  (∑ i, (supply i : ℤ) * u i) + ∑ j, (demand j : ℤ) * v j

def Certificate {I J : Type*} [Fintype I] [Fintype J]
    (supply : I → ℕ) (demand : J → ℕ) (cost : I → J → ℕ)
    (x : I → J → ℕ) (u : I → ℤ) (v : J → ℤ) : Prop :=
  Feasible supply demand x ∧
  (∀ i j, u i + v j ≤ (cost i j : ℤ)) ∧
  (objective cost x : ℤ) = dualValue supply demand u v

def chooseMin {α : Type*} (score : α → ℕ) (first : α) : List α → α
  | [] => first
  | a :: rest =>
      let b := chooseMin score a rest
      if score first ≤ score b then first else b

def chooseRoot {α : Type*} (score : Tree α → ℕ) (l r : Tree α) : Tree α :=
  chooseMin score (.fork l r) ((rootings l r).tail ++ (rootings r l).tail)

def matrixAt {I J X A : Type*} [DecidableEq A] (zero : A)
    (character : I → J → X → A) (t : Tree X) : I → J → ℕ :=
  fun i j => stemCost zero (t.map (character i j))

def lowerMatrix {I J X A : Type*} [DecidableEq A] (zero : A)
    (character : I → J → X → A) (l r : Tree X) : I → J → ℕ :=
  fun i j => pairLower zero ((Tree.fork l r).map (character i j))

def penaltyMatrix {I J X A : Type*} [DecidableEq A] (zero : A)
    (character : I → J → X → A) (t : Tree X) : I → J → ℕ :=
  fun i j => flexiblePenalty zero (t.map (character i j))

def quartet : Tree (Fin 4) :=
  .fork (.fork (.leaf 0) (.leaf 1)) (.fork (.leaf 2) (.leaf 3))

def quartetLeft : Tree (Fin 4) := .fork (.leaf 0) (.leaf 1)
def quartetRight : Tree (Fin 4) := .fork (.leaf 2) (.leaf 3)

def singletonZero (i : Fin 4) (j : Fin 4) : Fin 2 := if j = i then 0 else 1

end AllRootMisfits
-- END SHARED DEFINITIONS

namespace AllRootMisfitsChallenge
open AllRootMisfits
open scoped BigOperators
local notation "Tree" => AllRootMisfits.Tree
variable {α : Type*} [DecidableEq α]
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Lemma 1: unrestricted internal-edge optimum. Deliberate independent challenge hole. -/
theorem unrooted_optimal (t : Tree α) :
    (∀ x : Extension t, (fitch t).score ≤ internalCost t x) ∧
    ∃ x : Extension t, internalCost t x = (fitch t).score := by
  sorry

/-- Lemma 1: fixed-stem extension optimum. Deliberate independent challenge hole. -/
theorem stem_optimal (zero : α) (t : Tree α) :
    (∀ x : Extension t, stemCost zero t ≤ boundaryCost t x zero) ∧
    ∃ x : Extension t, boundaryCost t x zero = stemCost zero t := by
  sorry

/-- Lemma 1: root-invariant score identity. Deliberate independent challenge hole. -/
theorem join_score_assoc (s t u : Summary α) :
    (join (join s t) u).score = (join s (join t u)).score := by
  sorry

/-- Theorem 2: cached traversal correctness. Deliberate independent challenge hole. -/
theorem allScores_correct (zero : α) (l r : Tree α) :
    allScores zero l r = (allRootings l r).map (stemCost zero) := by
  sorry

/-- Lemma 1: root invariance. Deliberate independent challenge hole. -/
theorem allRootings_score (l r w : Tree α) (hw : w ∈ allRootings l r) :
    (fitch w).score = (fitch (.fork l r)).score := by
  sorry

/-- Theorem 2: all 2n-3 root edges. Deliberate independent challenge hole. -/
theorem allRootings_length (l r : Tree α) :
    (allRootings l r).length + 3 = 2 * (leafCount l + leafCount r) := by
  sorry

/-- Theorem 2: 5n-8 summary merges. Deliberate independent challenge hole. -/
theorem totalWork_count (l r : Tree α) :
    totalWork l r + 8 = 5 * (leafCount l + leafCount r) := by
  sorry

/-- Theorem 3: exact individual-root minimum. Deliberate independent challenge hole. -/
theorem individual_root_minimum (zero : α) (l r : Tree α) :
    (∀ w ∈ allRootings l r, pairLower zero (.fork l r) ≤ stemCost zero w) ∧
    ∃ w ∈ allRootings l r, stemCost zero w = pairLower zero (.fork l r) := by
  sorry

/-- Theorem 3: residual binary penalty. Deliberate independent challenge hole. -/
theorem stem_pairLower_decomposition (zero : α) (t : Tree α) :
    stemCost zero t = pairLower zero t + flexiblePenalty zero t := by
  sorry

/-- Theorem 2: taxon-indexed cost matrices. Deliberate independent challenge hole. -/
theorem matrix_scan_correct {X A : Type*} [DecidableEq X] [DecidableEq A]
    (zero : A) (character : I → J → X → A) (l r : Tree X) (i : I) (j : J) :
    allScores zero (l.map (character i j)) (r.map (character i j)) =
      (allRootings l r).map (fun t => matrixAt zero character t i j) := by
  sorry

/-- Theorem 3: root cost matrix decomposition. Deliberate independent challenge hole. -/
theorem root_matrix_decomposition {X A : Type*} [DecidableEq X] [DecidableEq A]
    (zero : A) (character : I → J → X → A) (l r t : Tree X)
    (ht : t ∈ allRootings l r) :
    matrixAt zero character t =
      fun i j => lowerMatrix zero character l r i j + penaltyMatrix zero character t i j := by
  sorry

/-- Theorem 4: exact transportation certificate. Deliberate independent challenge hole. -/
theorem certificate_optimal (supply : I → ℕ) (demand : J → ℕ)
    (c x : I → J → ℕ) (u : I → ℤ) (v : J → ℤ)
    (h : Certificate supply demand c x u v) : Optimal supply demand c x := by
  sorry

/-- Theorem 4: global all-root optimum. Deliberate independent challenge hole. -/
theorem all_root_certificate {X A : Type*} [DecidableEq X] [DecidableEq A]
    (zero : A) (character : I → J → X → A) (l r : Tree X)
    (supply : I → ℕ) (demand : J → ℕ)
    (flow : Tree X → I → J → ℕ) (u : Tree X → I → ℤ) (v : Tree X → J → ℤ)
    (cert : ∀ t ∈ allRootings l r,
      Certificate supply demand (matrixAt zero character t) (flow t) (u t) (v t)) :
    let score := fun t => objective (matrixAt zero character t) (flow t)
    let winner := chooseRoot score l r
    winner ∈ allRootings l r ∧
      ∀ t ∈ allRootings l r, ∀ x, Feasible supply demand x →
        objective (matrixAt zero character winner) (flow winner) ≤
          objective (matrixAt zero character t) x := by
  sorry

/-- Theorem 5: exact-baseline interval. Deliberate independent challenge hole. -/
theorem concrete_optimum_bounds {X A : Type*} [DecidableEq X] [DecidableEq A]
    (zero : A) (character : I → J → X → A) (l r t : Tree X)
    (ht : t ∈ allRootings l r) (supply : I → ℕ) (demand : J → ℕ)
    (x y : I → J → ℕ)
    (hx : Optimal supply demand (matrixAt zero character t) x)
    (hy : Optimal supply demand (lowerMatrix zero character l r) y) :
    objective (lowerMatrix zero character l r) y ≤ objective (matrixAt zero character t) x ∧
    objective (matrixAt zero character t) x ≤
      objective (lowerMatrix zero character l r) y + ∑ i, supply i := by
  sorry

/-- Theorem 5: full-mass root sensitivity. Deliberate independent challenge hole. -/
theorem concrete_root_sensitivity {X A : Type*} [DecidableEq X] [DecidableEq A]
    (zero : A) (character : I → J → X → A) (l r t w : Tree X)
    (ht : t ∈ allRootings l r) (hw : w ∈ allRootings l r)
    (supply : I → ℕ) (demand : J → ℕ) (x y : I → J → ℕ)
    (hx : Optimal supply demand (matrixAt zero character t) x)
    (hy : Optimal supply demand (matrixAt zero character w) y) :
    objective (matrixAt zero character t) x ≤
      objective (matrixAt zero character w) y + ∑ i, supply i := by
  sorry

/-- Theorem 5: common-root equality characterization. Deliberate independent challenge hole. -/
theorem concrete_common_root_iff {X A : Type*} [DecidableEq X] [DecidableEq A]
    (zero : A) (character : I → J → X → A) (l r t : Tree X)
    (ht : t ∈ allRootings l r) (supply : I → ℕ) (demand : J → ℕ)
    (x y : I → J → ℕ)
    (hx : Optimal supply demand (matrixAt zero character t) x)
    (hy : Optimal supply demand (lowerMatrix zero character l r) y) :
    objective (matrixAt zero character t) x = objective (lowerMatrix zero character l r) y ↔
      ∃ z, Optimal supply demand (lowerMatrix zero character l r) z ∧
        ∀ i j, z i j ≠ 0 →
          (zero ∈ leafStates (t.map (character i j)) →
            zero ∈ (fitch (t.map (character i j))).states) := by
  sorry

/-- Proposition 6: quartet common-root obstruction. Deliberate independent challenge hole. -/
theorem common_root_obstruction :
    (allRootings quartetLeft quartetRight).map
      (fun t => stemCost (0 : Fin 2) (t.map (singletonZero 0)) +
        stemCost (0 : Fin 2) (t.map (singletonZero 1))) = [4, 3, 3, 4, 4] ∧
    pairLower (0 : Fin 2) (quartet.map (singletonZero 0)) +
      pairLower (0 : Fin 2) (quartet.map (singletonZero 1)) = 2 := by
  sorry

/-- Proposition 6: sharpness at arbitrary mass. Deliberate independent challenge hole. -/
theorem sharp_sensitivity (mass : ℕ) :
    (allRootings quartetLeft quartetRight).map
      (fun t => mass * stemCost (0 : Fin 2) (t.map (singletonZero 0))) =
      [2 * mass, mass, 2 * mass, 2 * mass, 2 * mass] := by
  sorry

/-- Theorem 5: zero-cost destination slack. Deliberate independent challenge hole. -/
theorem constant_zero_cost {X : Type*} (zero : α) (t : Tree X) :
    stemCost zero (t.map (fun _ => zero)) = 0 := by
  sorry

/-- Theorem 5: sensitivity with unused target capacity. Deliberate independent challenge hole. -/
theorem optimal_root_sensitivity_weighted (supply : I → ℕ) (demand : J → ℕ)
    (base p q x y : I → J → ℕ) (cap : I → ℕ)
    (hp : ∀ i j, p i j ≤ cap i)
    (hx : Optimal supply demand (fun i j => base i j + p i j) x)
    (hy : Optimal supply demand (fun i j => base i j + q i j) y) :
    objective (fun i j => base i j + p i j) x ≤
      objective (fun i j => base i j + q i j) y + ∑ i, supply i * cap i := by
  sorry

/-- Theorem 5: baseline interval with unused target capacity. Deliberate independent challenge hole. -/
theorem optimum_weighted_bounds (supply : I → ℕ) (demand : J → ℕ)
    (base penalty x y : I → J → ℕ) (cap : I → ℕ)
    (hp : ∀ i j, penalty i j ≤ cap i)
    (hx : Optimal supply demand (fun i j => base i j + penalty i j) x)
    (hy : Optimal supply demand base y) :
    objective base y ≤ objective (fun i j => base i j + penalty i j) x ∧
    objective (fun i j => base i j + penalty i j) x ≤
      objective base y + ∑ i, supply i * cap i := by
  sorry

/-- Proposition 6: forced flow for one source type. Deliberate independent challenge hole. -/
theorem one_source_objective (supply : Fin 1 → ℕ) (demand : J → ℕ)
    (cost x : Fin 1 → J → ℕ) (hx : Feasible supply demand x) :
    objective cost x = ∑ j, demand j * cost 0 j := by
  sorry

end AllRootMisfitsChallenge
