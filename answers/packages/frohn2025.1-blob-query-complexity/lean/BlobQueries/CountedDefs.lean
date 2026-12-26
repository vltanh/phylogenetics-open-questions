module

public import BlobQueries.Defs

@[expose] public section

namespace BlobQueries

/-- A finite adaptive oracle program. Every oracle invocation is an `ask` node. -/
inductive OracleProgram (κ α : Type) where
  | done (value : α)
  | ask (query : κ) (next : Answer → OracleProgram κ α)

namespace OracleProgram

def bind {κ α β : Type} : OracleProgram κ α → (α → OracleProgram κ β) →
    OracleProgram κ β
  | .done a, f => f a
  | .ask q next, f => .ask q (fun answer => bind (next answer) f)

end OracleProgram

/-- The returned value and the ordered list of requests actually executed. -/
structure OracleRun (κ α : Type) where
  value : α
  queries : List κ

def evalOracle {κ α : Type} (oracle : κ → Answer) :
    OracleProgram κ α → OracleRun κ α
  | .done a => ⟨a, []⟩
  | .ask q next =>
    let result := evalOracle oracle (next (oracle q))
    ⟨result.value, q :: result.queries⟩

/-- An IO interpreter calls the supplied oracle once per `ask` node and returns
the same request trace shape. The mathematical bounds concern `evalOracle`. -/
def runOracleIO {κ α : Type} (oracle : κ → IO Answer) :
    OracleProgram κ α → IO (OracleRun κ α)
  | .done a => pure ⟨a, []⟩
  | .ask q next => do
    let answer ← oracle q
    let result ← runOracleIO oracle (next answer)
    pure ⟨result.value, q :: result.queries⟩

/-- A fixed-side test stops at the first answer that is not the requested split. -/
def programTest {κ : Type} : List κ → OracleProgram κ Bool
  | [] => .done true
  | q :: rest => .ask q (fun answer =>
      match answer with
      | .first => programTest rest
      | _ => .done false)

def allFirst {κ : Type} (oracle : κ → Answer) (queries : List κ) : Bool :=
  queries.all (fun q => decide (oracle q = .first))

structure SideTests (κ : Type) where
  awaySide : List κ
  pivotSide : List κ

def classOfSides : Bool → Bool → EdgeClass
  | true, true => .strong
  | false, true => .away
  | _, _ => .other

def classifyTests {κ : Type} (oracle : κ → Answer) (tests : SideTests κ) : EdgeClass :=
  classOfSides (allFirst oracle tests.awaySide) (allFirst oracle tests.pivotSide)

def programClassify {κ : Type} (tests : SideTests κ) : OracleProgram κ EdgeClass :=
  (programTest tests.awaySide).bind (fun a =>
    (programTest tests.pivotSide).bind (fun b => .done (classOfSides a b)))

/-- Classifications are retained with their candidates. No retained branch is
classified a second time when deciding the next search action. -/
def programSelect {β κ : Type} (tests : β → SideTests κ) :
    List β → OracleProgram κ (Option (β × EdgeClass))
  | [] => .done none
  | b :: rest => (programClassify (tests b)).bind (fun kind =>
      if exceptional kind then .done (some (b, kind)) else programSelect tests rest)

def programTournament {β κ : Type} (request : β → β → β → κ) :
    Nat → List β → OracleProgram κ (List β) :=
  Nat.rec (fun xs => .done xs) (fun _ recur xs =>
    List.casesOn xs (.done xs) (fun a tail₁ =>
      List.casesOn tail₁ (.done xs) (fun b tail₂ =>
        List.casesOn tail₂ (.done xs) (fun c rest =>
          .ask (request a b c) (fun answer => recur (picked answer a b c ++ rest))))))

/-- The executable interface specifies requests rather than assigning costs
to opaque classification operations. Geometric correctness remains a separate
contract on `abstractInterface`. -/
structure QueryInterface (σ β ρ κ : Type) where
  branches : σ → List β
  branches_nodup : ∀ s, (branches s).Nodup
  request : σ → β → β → β → κ
  tests : σ → β → SideTests κ
  child : σ → β → σ
  pivotAnswer : σ → ρ
  strongAnswer : σ → β → ρ

def abstractInterface {σ β ρ κ : Type} (I : QueryInterface σ β ρ κ)
    (oracle : κ → Answer) : Interface σ β ρ where
  branches := I.branches
  branches_nodup := I.branches_nodup
  query := fun s a b c => oracle (I.request s a b c)
  classify := fun s b => classifyTests oracle (I.tests s b)
  child := I.child
  pivotAnswer := I.pivotAnswer
  strongAnswer := I.strongAnswer

def programLocal {σ β ρ κ : Type} (I : QueryInterface σ β ρ κ)
    (s : σ) : OracleProgram κ (Step σ ρ) :=
  (programTournament (I.request s) (I.branches s).length (I.branches s)).bind
    (fun survivors => (programSelect (I.tests s) survivors).bind (fun selected =>
      .done (match selected with
        | none => .done (I.pivotAnswer s)
        | some (b, .away) => .more (I.child s b)
        | some (b, .strong) => .done (I.strongAnswer s b)
        | some (_, .other) => .done (I.pivotAnswer s))))

def programRun {σ β ρ κ : Type} (I : QueryInterface σ β ρ κ) :
    Nat → σ → OracleProgram κ (SearchResult ρ) :=
  Nat.rec (fun _ => .done ⟨none, 0⟩) (fun _ recur s =>
    (programLocal I s).bind (fun step =>
      Step.casesOn step
        (fun a => .done ⟨some a, 1⟩)
        (fun t => (recur t).bind (fun result =>
          .done ⟨result.answer, result.rounds + 1⟩))))

/-- The four taxa are ordered so that `.first` denotes the split `ab|cd`. -/
structure QuartetRequest (τ : Type) where
  a : τ
  b : τ
  c : τ
  d : τ
  deriving DecidableEq, Repr

def QuartetRequest.Valid {τ : Type} (q : QuartetRequest τ) : Prop :=
  [q.a, q.b, q.c, q.d].Nodup

/-- Exact fixed-side requests for nonempty sides `a :: as` and `b :: bs`,
when inserting `x`. Their total length is the old taxon count minus two. -/
def quartetSideTests {τ : Type} (x a b : τ) (as bs : List τ) :
    SideTests (QuartetRequest τ) where
  awaySide := as.map (fun z => ⟨b, x, a, z⟩)
  pivotSide := bs.map (fun z => ⟨a, x, b, z⟩)

end BlobQueries
