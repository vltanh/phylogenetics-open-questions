module

public import Std
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Probability.Moments.SubGaussian

@[expose] public section

noncomputable section

/-! Independent statements for the counted reconstruction protocol and empirical
concordance-factor inference. Network geometry and CF identifiability are
explicit application boundaries described in the accompanying manuscript. -/

-- BEGIN COPIED DEFINITIONS
-- Exact definitions from BlobQueries/Defs.lean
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

-- Exact definitions from BlobQueries/CountedDefs.lean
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

-- Exact definitions from BlobQueries/CappedDefs.lean
namespace BlobQueries

/-- Execute at most `budget` requests. A completed program returns its value
even at zero remaining budget; the next request at zero returns failure. -/
def limitProgram {κ α : Type} : Nat → OracleProgram κ α → OracleProgram κ (Option α)
  | _, .done value => .done (some value)
  | 0, .ask _ _ => .done none
  | budget + 1, .ask query next =>
      .ask query (fun answer => limitProgram budget (next answer))

end BlobQueries

-- Exact definitions from BlobQueries/ExpansionDefs.lean
namespace BlobQueries

/-- A rooted list of branches for weak-stem expansion. Each branch supplies
the fixed-side requests for its incoming edge and the branches beyond it.
`rest` is the remaining list at the current vertex. -/
inductive ExpansionPlan (ε κ : Type) where
  | nil
  | branch (tests : List κ) (edge : ε)
      (below rest : ExpansionPlan ε κ)

/-- The sum of fixed-side test lengths at one vertex. -/
def expansionLoad {ε κ : Type} : ExpansionPlan ε κ → Nat
  | .nil => 0
  | .branch tests _ _ rest => tests.length + expansionLoad rest

/-- Every descendant vertex has at most `n` listed fixed-side requests.
The root's load is stated separately. -/
def ExpansionLoads {ε κ : Type} (n : Nat) : ExpansionPlan ε κ → Prop
  | .nil => True
  | .branch _ _ below rest =>
      expansionLoad below ≤ n ∧ ExpansionLoads n below ∧ ExpansionLoads n rest

/-- Test each incident side once. Persisting sides are boundaries; a failed
side is a weak edge, so the algorithm visits its child and records the edge.
The returned list is precisely the edges selected for contraction. -/
def programExpansion {ε κ : Type} : ExpansionPlan ε κ → OracleProgram κ (List ε)
  | .nil => .done []
  | .branch tests edge below rest => (programTest tests).bind (fun persists =>
      if persists then programExpansion rest else
        (programExpansion below).bind (fun inside =>
          (programExpansion rest).bind (fun outside => .done (edge :: (inside ++ outside)))))

structure InsertionResult (γ : Type) where
  state : γ
  removed : Nat

/-- One insertion: counted stem search, concrete weak-edge expansion, then a
pure update. A strong-edge result uses the empty expansion plan. The fallback
is unreachable under the certified search hypotheses. -/
def programInsertion {σ β ρ κ ε γ : Type} (I : QueryInterface σ β ρ κ)
    (fuel : Nat) (s : σ) (expand : ρ → ExpansionPlan ε κ)
    (update : ρ → List ε → γ) (fallback : γ) : OracleProgram κ (InsertionResult γ) :=
  (programRun I fuel s).bind (fun found =>
    Option.elim found.answer (.done ⟨fallback, 0⟩) (fun location =>
      (programExpansion (expand location)).bind (fun removed =>
        .done ⟨update location removed, removed.length⟩)))

/-- Execute insertions on the evolving state. Later oracle requests can depend
on all answers and state updates from earlier insertions. -/
def programReconstruct {γ ι κ : Type}
    (insert : γ → ι → OracleProgram κ (InsertionResult γ)) :
    List ι → γ → OracleProgram κ γ
  | [], state => .done state
  | item :: rest, state => (insert state item).bind (fun result =>
      programReconstruct insert rest result.state)

/-- Full adaptive reconstruction from counted search, concrete weak expansion
and pure state updates. Its oracle calls are all explicit `ask` nodes. -/
def programReconstruction {σ β ρ κ ε γ ι : Type} (I : QueryInterface σ β ρ κ)
    (size : σ → Nat) (prepare : γ → ι → σ)
    (expand : γ → ι → ρ → ExpansionPlan ε κ)
    (update : γ → ι → ρ → List ε → γ) (items : List ι) (state : γ) :
    OracleProgram κ γ :=
  programReconstruct (fun current item =>
    programInsertion I (size (prepare current item) + 1) (prepare current item)
      (expand current item) (update current item) current) items state

end BlobQueries

-- Exact definitions from BlobQueries/CFDefs.lean
namespace BlobQueries

open scoped BigOperators

/-- Decode the unique equal pair of concordance factors. Its remaining coordinate
names the quartet split, regardless of whether that coordinate is largest. -/
def decodeEqualities (eq01 eq02 eq12 : Bool) : Answer :=
  if !eq01 && !eq02 && eq12 then .first
  else if !eq01 && eq02 && !eq12 then .second
  else if eq01 && !eq02 && !eq12 then .third
  else .unresolved

/-- The three unrooted quartet concordance factors, in split order. -/
abbrev ConcordanceFactors := Fin 3 → ℝ

def exactCF (p : ConcordanceFactors) : Answer :=
  decodeEqualities (decide (p 0 = p 1)) (decide (p 0 = p 2))
    (decide (p 1 = p 2))

/-- A conservative threshold decoder: precisely one close pair identifies the
remaining split; ambiguous and fully separated patterns are unresolved. -/
def thresholdCF (threshold : ℝ) (p : ConcordanceFactors) : Answer :=
  decodeEqualities (decide (|p 0 - p 1| ≤ threshold))
    (decide (|p 0 - p 2| ≤ threshold))
    (decide (|p 1 - p 2| ≤ threshold))

/-- Every nonzero pairwise gap is separated from zero by `margin`. -/
def CFSeparated (margin : ℝ) (p : ConcordanceFactors) : Prop :=
  ∀ i j, p i ≠ p j → margin ≤ |p i - p j|

/-- Event mass for a finite sample space. Normalized nonnegative weights give
probabilities; the union bounds need only nonnegativity. -/
def eventMass {Ω : Type} [Fintype Ω] (weight : Ω → ℝ) (event : Ω → Bool) : ℝ :=
  ∑ ω, if event ω then weight ω else 0

/-- Empirical quartet concordance factors from bounded per-locus observations. -/
def empiricalCF {κ Ω : Type} {M : ℕ}
    (X : κ → Fin 3 → Fin M → Ω → ℝ) (sample : Ω) (query : κ) : ConcordanceFactors :=
  fun coordinate => (∑ locus, X query coordinate locus sample) / (M : ℝ)

end BlobQueries
-- END COPIED DEFINITIONS

namespace BlobQueriesChallenge

open BlobQueries MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

theorem tournament_certificate {α : Type} (query : α → α → α → Answer)
    (xs : List α) (target : α) (hquery : Responsive query target)
    (hnd : xs.Nodup) (htarget : target ∈ xs) :
    target ∈ (reduce query xs.length xs).survivors ∧
    (reduce query xs.length xs).survivors.length ≤ 2 ∧
    (reduce query xs.length xs).calls ≤ xs.length := by
  sorry

theorem responsive_of_cut {α : Type} (query : α → α → α → Answer) (target : α)
    (hcyclic : ∀ a b c, query b c a = rotate (query a b c))
    (hcut : ∀ b c, target ≠ b → target ≠ c → b ≠ c → query target b c = .first) :
    Responsive query target := by
  sorry

theorem compressed_test_iff {α : Type} (Q : α → Prop) (A : α → Prop)
    (rep : α → α) (anchor : α)
    (hside : ∀ z, A z → A (rep z))
    (hautomatic : ∀ z, A z → z ≠ anchor → rep z = anchor → Q z)
    (hsubstitute : ∀ z, A z → rep z ≠ anchor → (Q z ↔ Q (rep z))) :
    (∀ z, A z → z ≠ anchor → Q z) ↔
      (∀ z, A z → rep z ≠ anchor → Q (rep z)) := by
  sorry

theorem compressed_size_contraction (old next : Nat)
    (hlarge : 4 ≤ old) (hhalf : 2 * next ≤ old + 2) :
    4 * next ≤ 3 * old := by
  sorry

theorem compressed_localStep_sound {σ β ρ : Type} (I : Interface σ β ρ)
    (Valid : σ → Prop) (Correct : ρ → Prop) (size : σ → Nat)
    (hresponsive : ∀ s, Valid s → ∀ b ∈ I.branches s,
      exceptional (I.classify s b) = true → Responsive (I.query s) b)
    (haway : ∀ s, Valid s → ∀ b ∈ I.branches s, I.classify s b = .away →
      Valid (I.child s b) ∧ 4 * size (I.child s b) ≤ 3 * size s)
    (hstrong : ∀ s, Valid s → ∀ b ∈ I.branches s, I.classify s b = .strong →
      Correct (I.strongAnswer s b))
    (hpivot : ∀ s, Valid s →
      (∀ b ∈ I.branches s, exceptional (I.classify s b) = false) →
      Correct (I.pivotAnswer s)) :
    LinearStepSound (localStep I) Valid Correct size := by
  sorry

theorem linear_search {σ β ρ : Type} (I : Interface σ β ρ)
    (Valid : σ → Prop) (Correct : ρ → Prop) (size : σ → Nat)
    (hsound : LinearStepSound (localStep I) Valid Correct size)
    (hpositive : ∀ s, Valid s → 0 < size s)
    (hdegree : ∀ s, Valid s → (I.branches s).length ≤ size s)
    (s : σ) (hs : Valid s) :
    (∃ answer, (run (localStep I) (size s + 1) s).answer = some answer ∧
      Correct answer) ∧
    runCost (localStep I)
      (fun t => (reduce (I.query t) (I.branches t).length (I.branches t)).calls +
        (reduce (I.query t) (I.branches t).length (I.branches t)).survivors.length * size t)
      (size s + 1) s ≤ 12 * size s := by
  sorry

theorem ledger_conservation {before after : Nat} {removed : List Nat}
    (h : Ledger before after removed) :
    after + removed.sum ≤ before + removed.length := by
  sorry

theorem quadratic_reconstruction_budget (n after : Nat) (stages : List Stage)
    (hstage : ∀ s ∈ stages, StageBound n s)
    (hledger : Ledger 0 after (removedEdges stages))
    (hcount : stages.length ≤ n) : totalCalls stages ≤ 14 * n * n := by
  sorry

theorem counted_linear_search {σ β ρ κ : Type} (I : QueryInterface σ β ρ κ)
    (oracle : κ → Answer) (Valid : σ → Prop) (Correct : ρ → Prop) (size : σ → Nat)
    (hsound : LinearStepSound (localStep (abstractInterface I oracle)) Valid Correct size)
    (hpositive : ∀ s, Valid s → 0 < size s)
    (hdegree : ∀ s, Valid s → (I.branches s).length ≤ size s)
    (htests : ∀ s, Valid s → ∀ b ∈ I.branches s,
      (I.tests s b).awaySide.length + (I.tests s b).pivotSide.length ≤ size s)
    (s : σ) (hs : Valid s) :
    (∃ answer, (evalOracle oracle (programRun I (size s + 1) s)).value.answer =
      some answer ∧ Correct answer) ∧
    (evalOracle oracle (programRun I (size s + 1) s)).queries.length ≤ 12 * size s := by
  sorry

theorem programExpansion_budget {ε κ : Type} (oracle : κ → Answer)
    (plan : ExpansionPlan ε κ) (n : Nat)
    (hroot : expansionLoad plan ≤ n) (hloads : ExpansionLoads n plan) :
    (evalOracle oracle (programExpansion plan)).queries.length ≤
      n * ((evalOracle oracle (programExpansion plan)).value.length + 1) := by
  sorry

theorem concrete_reconstruction_budget {σ β ρ κ ε γ ι : Type}
    (I : QueryInterface σ β ρ κ) (oracle : κ → Answer)
    (size : σ → Nat) (prepare : γ → ι → σ)
    (expand : γ → ι → ρ → ExpansionPlan ε κ)
    (update : γ → ι → ρ → List ε → γ)
    (Valid : List ι → γ → Prop) (SearchValid : γ → ι → σ → Prop)
    (Correct : γ → ι → ρ → Prop) (edges : γ → Nat) (n : Nat)
    (hstart : ∀ item rest state, Valid (item :: rest) state →
      SearchValid state item (prepare state item) ∧ size (prepare state item) ≤ n)
    (hsound : ∀ state item,
      LinearStepSound (localStep (abstractInterface I oracle))
        (SearchValid state item) (Correct state item) size)
    (hpositive : ∀ state item s, SearchValid state item s → 0 < size s)
    (hdegree : ∀ state item s, SearchValid state item s → (I.branches s).length ≤ size s)
    (htests : ∀ state item s, SearchValid state item s → ∀ b ∈ I.branches s,
      (I.tests s b).awaySide.length + (I.tests s b).pivotSide.length ≤ size s)
    (hroot : ∀ state item location, Correct state item location →
      expansionLoad (expand state item location) ≤ n)
    (hloads : ∀ state item location, Correct state item location →
      ExpansionLoads n (expand state item location))
    (hupdate : ∀ item rest state, Valid (item :: rest) state →
      ∀ location, Correct state item location →
      let removed := (evalOracle oracle (programExpansion (expand state item location))).value
      Valid rest (update state item location removed) ∧
        edges (update state item location removed) + removed.length ≤ edges state + 1)
    (items : List ι) (state : γ) (hvalid : Valid items state)
    (hcount : items.length ≤ n) (hinitial : edges state = 0) :
    Valid [] (evalOracle oracle
      (programReconstruction I size prepare expand update items state)).value ∧
    (evalOracle oracle
      (programReconstruction I size prepare expand update items state)).queries.length ≤ 14 * n * n := by
  sorry

theorem evalOracle_replay {κ α : Type} (reference observed : κ → Answer)
    (program : OracleProgram κ α) :
    (∀ q ∈ (evalOracle reference program).queries, observed q = reference q) →
    evalOracle observed program = evalOracle reference program := by
  sorry

theorem thresholdCF_quarter_margin (p observed : ConcordanceFactors)
    (margin : ℝ) (hsep : CFSeparated margin p)
    (herr : ∀ i, |observed i - p i| < margin / 4) :
    thresholdCF (margin / 2) observed = exactCF p := by
  sorry

theorem cf_program_replay {κ α : Type} (program : OracleProgram κ α)
    (trueCF observedCF : κ → ConcordanceFactors) (margin : ℝ)
    (hsep : ∀ q ∈ (evalOracle (fun q => exactCF (trueCF q)) program).queries,
      CFSeparated margin (trueCF q))
    (herr : ∀ q ∈ (evalOracle (fun q => exactCF (trueCF q)) program).queries,
      ∀ i, |observedCF q i - trueCF q i| < margin / 4) :
    evalOracle (fun q => thresholdCF (margin / 2) (observedCF q)) program =
      evalOracle (fun q => exactCF (trueCF q)) program := by
  sorry

theorem oracle_failure_mass_le_product {Ω κ α : Type} [Fintype Ω] [DecidableEq α]
    (weight : Ω → ℝ) (hw : ∀ ω, 0 ≤ weight ω)
    (reference : κ → Answer) (observed : Ω → κ → Answer)
    (program : OracleProgram κ α) (bound : ℝ)
    (hbound : ∀ q ∈ (evalOracle reference program).queries,
      eventMass weight (fun ω => decide (observed ω q ≠ reference q)) ≤ bound) :
    eventMass weight (fun ω => decide ((evalOracle (observed ω) program).value ≠
      (evalOracle reference program).value)) ≤
      ((evalOracle reference program).queries.length : ℝ) * bound := by
  sorry

theorem bounded_average_two_sided {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : ℕ} (hM : 0 < M)
    (X : Fin M → Ω → ℝ) (p : ℝ)
    (hindep : iIndepFun X μ)
    (hmeas : ∀ i, AEMeasurable (X i) μ)
    (hbounded : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ i, (∫ ω, X i ω ∂μ) = p)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |(∑ i, X i ω) / (M : ℝ) - p|} ≤
      2 * Real.exp (-2 * (M : ℝ) * ε ^ 2) := by
  sorry

theorem cf_uniform_concentration {Ω Q : Type} [MeasurableSpace Ω] [Fintype Q]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : ℕ} (hM : 0 < M)
    (X : Q → Fin 3 → Fin M → Ω → ℝ) (p : Q → Fin 3 → ℝ)
    (hindep : ∀ q j, iIndepFun (X q j) μ)
    (hmeas : ∀ q j i, AEMeasurable (X q j i) μ)
    (hbounded : ∀ q j i, ∀ᵐ ω ∂μ, X q j i ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ q j i, (∫ ω, X q j i ω ∂μ) = p q j)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ∃ q j, ε ≤ |(∑ i, X q j i ω) / (M : ℝ) - p q j|} ≤
      (6 * (Fintype.card Q : ℝ)) * Real.exp (-2 * (M : ℝ) * ε ^ 2) := by
  sorry

theorem cf_reconstruction_failure_bound {κ α Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : ℕ} (hM : 0 < M)
    (program : OracleProgram κ α) (trueCF : κ → ConcordanceFactors)
    (X : κ → Fin 3 → Fin M → Ω → ℝ)
    (margin error threshold : ℝ) (herror : 0 ≤ error)
    (hsep : ∀ q ∈ (evalOracle (fun q => exactCF (trueCF q)) program).queries,
      CFSeparated margin (trueCF q))
    (hlow : 2 * error ≤ threshold) (hhigh : threshold + 2 * error ≤ margin)
    (hindep : ∀ q j, iIndepFun (X q j) μ)
    (hmeas : ∀ q j i, AEMeasurable (X q j i) μ)
    (hbounded : ∀ q j i, ∀ᵐ ω ∂μ, X q j i ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ q j i, (∫ ω, X q j i ω ∂μ) = trueCF q j) :
    μ.real {ω | (evalOracle (fun q => thresholdCF threshold (empiricalCF X ω q))
      program).value ≠ (evalOracle (fun q => exactCF (trueCF q)) program).value} ≤
      (6 * ((evalOracle (fun q => exactCF (trueCF q)) program).queries.length : ℝ)) *
        Real.exp (-2 * (M : ℝ) * error ^ 2) := by
  sorry

theorem cf_reconstruction_quadratic_failure_bound {κ α Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : ℕ} (hM : 0 < M)
    (program : OracleProgram κ α) (trueCF : κ → ConcordanceFactors)
    (X : κ → Fin 3 → Fin M → Ω → ℝ)
    (n : ℕ) (margin : ℝ) (hmargin : 0 < margin)
    (hqueries : (evalOracle (fun q => exactCF (trueCF q)) program).queries.length ≤ 14 * n ^ 2)
    (hsep : ∀ q ∈ (evalOracle (fun q => exactCF (trueCF q)) program).queries,
      CFSeparated margin (trueCF q))
    (hindep : ∀ q j, iIndepFun (X q j) μ)
    (hmeas : ∀ q j i, AEMeasurable (X q j i) μ)
    (hbounded : ∀ q j i, ∀ᵐ ω ∂μ, X q j i ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ q j i, (∫ ω, X q j i ω ∂μ) = trueCF q j) :
    μ.real {ω | (evalOracle (fun q => thresholdCF (margin / 2) (empiricalCF X ω q))
      program).value ≠ (evalOracle (fun q => exactCF (trueCF q)) program).value} ≤
      (84 * (n : ℝ) ^ 2) * Real.exp (-(M : ℝ) * margin ^ 2 / 8) := by
  sorry

theorem limitProgram_queries {κ α : Type} (oracle : κ → Answer)
    (budget : Nat) (program : OracleProgram κ α) :
    (evalOracle oracle (limitProgram budget program)).queries.length ≤ budget := by
  sorry

theorem limitProgram_exact {κ α : Type} (oracle : κ → Answer)
    (budget : Nat) (program : OracleProgram κ α)
    (hbound : (evalOracle oracle program).queries.length ≤ budget) :
    evalOracle oracle (limitProgram budget program) =
      ⟨some (evalOracle oracle program).value, (evalOracle oracle program).queries⟩ := by
  sorry

theorem limitProgram_error_on_reference_trace {κ α : Type}
    (reference observed : κ → Answer) (budget : Nat) (program : OracleProgram κ α)
    (hbound : (evalOracle reference program).queries.length ≤ budget)
    (hbad : (evalOracle observed (limitProgram budget program)).value ≠
      some (evalOracle reference program).value) :
    ∃ q ∈ (evalOracle reference program).queries, observed q ≠ reference q := by
  sorry

theorem cf_capped_reconstruction_bound {κ α Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : ℕ} (hM : 0 < M)
    (program : OracleProgram κ α) (trueCF : κ → ConcordanceFactors)
    (X : κ → Fin 3 → Fin M → Ω → ℝ)
    (n : ℕ) (margin : ℝ) (hmargin : 0 < margin)
    (hqueries : (evalOracle (fun q => exactCF (trueCF q)) program).queries.length ≤ 14 * n ^ 2)
    (hsep : ∀ q ∈ (evalOracle (fun q => exactCF (trueCF q)) program).queries,
      CFSeparated margin (trueCF q))
    (hindep : ∀ q j, iIndepFun (X q j) μ)
    (hmeas : ∀ q j i, AEMeasurable (X q j i) μ)
    (hbounded : ∀ q j i, ∀ᵐ ω ∂μ, X q j i ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ q j i, (∫ ω, X q j i ω ∂μ) = trueCF q j) :
    (∀ ω, (evalOracle (fun q => thresholdCF (margin / 2) (empiricalCF X ω q))
      (limitProgram (14 * n ^ 2) program)).queries.length ≤ 14 * n ^ 2) ∧
    μ.real {ω | (evalOracle (fun q => thresholdCF (margin / 2) (empiricalCF X ω q))
      (limitProgram (14 * n ^ 2) program)).value ≠
        some (evalOracle (fun q => exactCF (trueCF q)) program).value} ≤
      (84 * (n : ℝ) ^ 2) * Real.exp (-(M : ℝ) * margin ^ 2 / 8) := by
  sorry

end BlobQueriesChallenge
