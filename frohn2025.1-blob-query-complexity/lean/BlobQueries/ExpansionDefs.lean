module

public import BlobQueries.CountedDefs

@[expose] public section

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
    match found.answer with
    | none => .done ⟨fallback, 0⟩
    | some location => (programExpansion (expand location)).bind (fun removed =>
        .done ⟨update location removed, removed.length⟩))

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
