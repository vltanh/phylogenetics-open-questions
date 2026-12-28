module

public import Std

@[expose] public section

/-! Definitions for the executable branch tournament and certified stem search.

The contracts are explicit. They do not define phylogenetic networks or claim
to formalize Frohn et al.'s network-to-stem theorems.
-/

namespace BlobQueries

inductive Answer where
  | first | second | third | unresolved
  deriving DecidableEq, Repr

def rotate : Answer → Answer
  | .first => .third
  | .second => .first
  | .third => .second
  | .unresolved => .unresolved

def picked {α : Type} (r : Answer) (a b c : α) : List α :=
  match r with
  | .first => [a]
  | .second => [b]
  | .third => [c]
  | .unresolved => []

structure Reduction (α : Type) where
  survivors : List α
  calls : Nat
  deriving Repr

def reduce {α : Type} (query : α → α → α → Answer) : Nat → List α → Reduction α
  | 0, xs => ⟨xs, 0⟩
  | fuel + 1, a :: b :: c :: rest =>
      let r := reduce query fuel (picked (query a b c) a b c ++ rest)
      ⟨r.survivors, r.calls + 1⟩
  | _ + 1, xs => ⟨xs, 0⟩

def Responsive {α : Type} (query : α → α → α → Answer) (target : α) : Prop :=
  ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
    target ∈ [a, b, c] → target ∈ picked (query a b c) a b c

inductive EdgeClass where
  | away | strong | other
  deriving DecidableEq, Repr

def exceptional (e : EdgeClass) : Bool :=
  match e with
  | .away | .strong => true
  | .other => false

inductive Step (σ ρ : Type) where
  | done (answer : ρ)
  | more (state : σ)

structure Interface (σ β ρ : Type) where
  branches : σ → List β
  branches_nodup : ∀ s, (branches s).Nodup
  query : σ → β → β → β → Answer
  classify : σ → β → EdgeClass
  child : σ → β → σ
  pivotAnswer : σ → ρ
  strongAnswer : σ → β → ρ

def localStep {σ β ρ : Type} (I : Interface σ β ρ) (s : σ) : Step σ ρ :=
  let bs := I.branches s
  let left := (reduce (I.query s) bs.length bs).survivors
  match left.find? (fun b => exceptional (I.classify s b)) with
  | none => .done (I.pivotAnswer s)
  | some b =>
    match I.classify s b with
    | .away => .more (I.child s b)
    | .strong => .done (I.strongAnswer s b)
    | .other => .done (I.pivotAnswer s)

structure SearchResult (ρ : Type) where
  answer : Option ρ
  rounds : Nat

def run {σ ρ : Type} (step : σ → Step σ ρ) : Nat → σ → SearchResult ρ
  | 0, _ => ⟨none, 0⟩
  | fuel + 1, s =>
      match step s with
      | .done a => ⟨some a, 1⟩
      | .more t =>
          let r := run step fuel t
          ⟨r.answer, r.rounds + 1⟩

def runCost {σ ρ : Type} (step : σ → Step σ ρ) (cost : σ → Nat) : Nat → σ → Nat
  | 0, _ => 0
  | fuel + 1, s =>
      match step s with
      | .done _ => cost s
      | .more t => cost s + runCost step cost fuel t

def StepSound {σ ρ : Type} (step : σ → Step σ ρ)
    (Valid : σ → Prop) (Correct : ρ → Prop) (size : σ → Nat) : Prop :=
  ∀ s, Valid s →
    match step s with
    | .done a => Correct a
    | .more t => Valid t ∧ 2 * size t ≤ size s

/-- Conservation of internal edges. An insertion creates at most one net
internal edge; `removed` records the contracted weak edges. -/
inductive Ledger : Nat → Nat → List Nat → Prop where
  | nil (edges : Nat) : Ledger edges edges []
  | cons {before middle after created removed : Nat} {rest : List Nat}
      (hcreated : created ≤ 1)
      (hbalance : middle + removed = before + created)
      (tail : Ledger middle after rest) :
      Ledger before after (removed :: rest)

def totalBudget (n levels : Nat) : List Nat → Nat
  | [] => 0
  | removed :: rest => n * (3 * levels + 1) + n * removed + totalBudget n levels rest

def LinearStepSound {σ ρ : Type} (step : σ → Step σ ρ)
    (Valid : σ → Prop) (Correct : ρ → Prop) (size : σ → Nat) : Prop :=
  ∀ s, Valid s →
    match step s with
    | .done a => Correct a
    | .more t => Valid t ∧ 4 * size t ≤ 3 * size s

structure Stage where
  searchCalls : Nat
  expansionCalls : Nat
  removedEdges : Nat

def totalCalls (stages : List Stage) : Nat :=
  @List.sum Nat ⟨Nat.add⟩ ⟨Nat.zero⟩
    (stages.map (fun s => s.searchCalls + s.expansionCalls))

def removedEdges (stages : List Stage) : List Nat :=
  stages.map Stage.removedEdges

def StageBound (n : Nat) (s : Stage) : Prop :=
  s.searchCalls ≤ 12 * n ∧ s.expansionCalls ≤ n * (s.removedEdges + 1)

end BlobQueries
