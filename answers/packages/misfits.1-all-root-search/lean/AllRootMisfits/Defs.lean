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
