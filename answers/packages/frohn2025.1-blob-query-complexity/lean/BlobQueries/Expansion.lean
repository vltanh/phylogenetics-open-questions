module

public import BlobQueries.ExpansionDefs
public import BlobQueries.Counted

@[expose] public section

namespace BlobQueries

/-- Charge the root's listed requests directly, and at most `n` additional
requests for every weak edge followed to a new vertex. -/
theorem programExpansion_load_cost {ε κ : Type} (oracle : κ → Answer)
    (plan : ExpansionPlan ε κ) (n : Nat) (hloads : ExpansionLoads n plan) :
    (evalOracle oracle (programExpansion plan)).queries.length ≤
      expansionLoad plan + n * (evalOracle oracle (programExpansion plan)).value.length := by
  induction plan with
  | nil => simp [programExpansion, evalOracle, expansionLoad]
  | branch tests edge below rest ihBelow ihRest =>
    have hb := hloads.1
    have hi := ihBelow hloads.2.1
    have hr := ihRest hloads.2.2
    have ht := programTest_queries oracle tests
    cases h : (evalOracle oracle (programTest tests)).value <;>
      simp only [programExpansion, evalOracle_bind, h, Bool.false_eq_true, ↓reduceIte,
        evalOracle, List.append_nil, List.length_append, List.length_cons,
        expansionLoad, Nat.mul_add, Nat.mul_one] <;> omega

/-- The weak expansion makes at most `n(s+1)` actual requests when it returns
`s` weak edges. Each visited vertex has a list budget of at most `n`. -/
theorem programExpansion_budget {ε κ : Type} (oracle : κ → Answer)
    (plan : ExpansionPlan ε κ) (n : Nat)
    (hroot : expansionLoad plan ≤ n) (hloads : ExpansionLoads n plan) :
    (evalOracle oracle (programExpansion plan)).queries.length ≤
      n * ((evalOracle oracle (programExpansion plan)).value.length + 1) := by
  have h := programExpansion_load_cost oracle plan n hloads
  simp only [Nat.mul_add, Nat.mul_one]
  omega

theorem programInsertion_execution {σ β ρ κ ε γ : Type}
    (I : QueryInterface σ β ρ κ) (oracle : κ → Answer) (fuel : Nat) (s : σ)
    (expand : ρ → ExpansionPlan ε κ) (update : ρ → List ε → γ) (fallback : γ)
    (location : ρ)
    (hfound : (evalOracle oracle (programRun I fuel s)).value.answer = some location) :
    evalOracle oracle (programInsertion I fuel s expand update fallback) =
      let search := evalOracle oracle (programRun I fuel s)
      let expansion := evalOracle oracle (programExpansion (expand location))
      ⟨⟨update location expansion.value, expansion.value.length⟩,
        search.queries ++ expansion.queries⟩ := by
  simp [programInsertion, evalOracle_bind, hfound, evalOracle]

/-- The complete insertion program, including concrete weak expansion, has
the bound needed by internal-edge amortization. -/
theorem programInsertion_budget {σ β ρ κ ε γ : Type}
    (I : QueryInterface σ β ρ κ) (oracle : κ → Answer)
    (Valid : σ → Prop) (Correct : ρ → Prop) (size : σ → Nat)
    (hsound : LinearStepSound (localStep (abstractInterface I oracle)) Valid Correct size)
    (hpositive : ∀ s, Valid s → 0 < size s)
    (hdegree : ∀ s, Valid s → (I.branches s).length ≤ size s)
    (htests : ∀ s, Valid s → ∀ b ∈ I.branches s,
      (I.tests s b).awaySide.length + (I.tests s b).pivotSide.length ≤ size s)
    (s : σ) (hs : Valid s) (n : Nat) (hsize : size s ≤ n)
    (expand : ρ → ExpansionPlan ε κ) (update : ρ → List ε → γ) (fallback : γ)
    (hroot : ∀ location, Correct location → expansionLoad (expand location) ≤ n)
    (hloads : ∀ location, Correct location → ExpansionLoads n (expand location)) :
    (evalOracle oracle (programInsertion I (size s + 1) s expand update fallback)).queries.length ≤
      13 * n + n *
        (evalOracle oracle (programInsertion I (size s + 1) s expand update fallback)).value.removed := by
  obtain ⟨⟨location, hfound, hcorrect⟩, hsearch⟩ :=
    counted_linear_search I oracle Valid Correct size hsound hpositive hdegree htests s hs
  have hsearch' := Nat.le_trans hsearch (Nat.mul_le_mul_left 12 hsize)
  have hexpand := programExpansion_budget oracle (expand location) n
    (hroot location hcorrect) (hloads location hcorrect)
  simp only [Nat.mul_add, Nat.mul_one] at hexpand
  rw [programInsertion_execution I oracle (size s + 1) s expand update fallback
    location hfound]
  simp only [List.length_append]
  omega

/-- The internal-edge potential is evaluated on the actually returned states.
The insertion bound is supplied by `programInsertion_budget`; the other two
contracts are validity preservation and the geometric edge balance. -/
theorem reconstruction_potential {γ ι κ : Type}
    (insert : γ → ι → OracleProgram κ (InsertionResult γ)) (oracle : κ → Answer)
    (Valid : List ι → γ → Prop) (edges : γ → Nat) (n : Nat)
    (hstep : ∀ item rest state, Valid (item :: rest) state →
      let result := evalOracle oracle (insert state item)
      Valid rest result.value.state ∧
      edges result.value.state + result.value.removed ≤ edges state + 1 ∧
      result.queries.length ≤ 13 * n + n * result.value.removed)
    (items : List ι) (state : γ) (hvalid : Valid items state) :
    Valid [] (evalOracle oracle (programReconstruct insert items state)).value ∧
      (evalOracle oracle (programReconstruct insert items state)).queries.length +
        n * edges (evalOracle oracle (programReconstruct insert items state)).value ≤
      14 * n * items.length + n * edges state := by
  induction items generalizing state with
  | nil => simpa [programReconstruct, evalOracle] using hvalid
  | cons item rest ih =>
    have h := hstep item rest state hvalid
    have hr := ih (evalOracle oracle (insert state item)).value.state h.1
    have hb := Nat.mul_le_mul_left n h.2.1
    simp only [Nat.mul_add, Nat.mul_one] at hb
    simp only [programReconstruct, evalOracle_bind, List.length_append, List.length_cons,
      Nat.mul_succ]
    exact ⟨hr.1, by omega⟩

/-- At most `n` actual adaptive insertions starting with no internal edges make
at most `14 n²` primitive oracle requests. This is a bound on the full execution
trace, not a list of externally assigned stage costs. -/
theorem counted_reconstruction_budget {γ ι κ : Type}
    (insert : γ → ι → OracleProgram κ (InsertionResult γ)) (oracle : κ → Answer)
    (Valid : List ι → γ → Prop) (edges : γ → Nat) (n : Nat)
    (hstep : ∀ item rest state, Valid (item :: rest) state →
      let result := evalOracle oracle (insert state item)
      Valid rest result.value.state ∧
      edges result.value.state + result.value.removed ≤ edges state + 1 ∧
      result.queries.length ≤ 13 * n + n * result.value.removed)
    (items : List ι) (state : γ) (hvalid : Valid items state)
    (hcount : items.length ≤ n) (hinitial : edges state = 0) :
    Valid [] (evalOracle oracle (programReconstruct insert items state)).value ∧
      (evalOracle oracle (programReconstruct insert items state)).queries.length ≤ 14 * n * n := by
  have h := reconstruction_potential insert oracle Valid edges n hstep items state hvalid
  have hc := Nat.mul_le_mul_left (14 * n) hcount
  simp only [hinitial, Nat.mul_zero, Nat.add_zero] at h
  exact ⟨h.1, by omega⟩

/-- Composed query bound for the actual reconstruction protocol. Every local
query bound is derived from counted search and the explicit expansion plan.
The remaining hypotheses are geometric correctness and edge conservation,
with structural bounds on branches and fixed-side request lists. -/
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
  unfold programReconstruction
  apply counted_reconstruction_budget _ oracle Valid edges n ?_ items state hvalid hcount hinitial
  intro item rest current hc
  obtain ⟨hvalidSearch, hsize⟩ := hstart item rest current hc
  obtain ⟨⟨location, hfound, hcorrect⟩, _⟩ := counted_linear_search I oracle
    (SearchValid current item) (Correct current item) size
    (hsound current item) (hpositive current item) (hdegree current item)
    (htests current item) (prepare current item) hvalidSearch
  have hg := hupdate item rest current hc location hcorrect
  have heq := programInsertion_execution I oracle (size (prepare current item) + 1)
    (prepare current item) (expand current item) (update current item) current location hfound
  have hb := programInsertion_budget I oracle (SearchValid current item)
    (Correct current item) size (hsound current item) (hpositive current item)
    (hdegree current item) (htests current item) (prepare current item) hvalidSearch n hsize
    (expand current item) (update current item) current (hroot current item) (hloads current item)
  exact ⟨by simpa only [heq] using hg.1, by simpa only [heq] using hg.2, hb⟩

end BlobQueries
