module

public import BlobQueries.CappedDefs
public import BlobQueries.TraceReplay

@[expose] public section

namespace BlobQueries

/-- The cap bounds actual requests for every oracle, including inconsistent
answers that violate the geometric hypotheses of the reconstruction. -/
theorem limitProgram_queries {κ α : Type} (oracle : κ → Answer)
    (budget : Nat) (program : OracleProgram κ α) :
    (evalOracle oracle (limitProgram budget program)).queries.length ≤ budget := by
  induction budget generalizing program with
  | zero =>
      cases program <;> simp [limitProgram, evalOracle]
  | succ budget ih =>
      cases program with
      | done value => simp [limitProgram, evalOracle]
      | ask query next =>
          simpa [limitProgram, evalOracle] using
            Nat.succ_le_succ (ih (next (oracle query)))

/-- A sufficient cap preserves both the value and the entire actual trace. -/
theorem limitProgram_exact {κ α : Type} (oracle : κ → Answer)
    (budget : Nat) (program : OracleProgram κ α)
    (hbound : (evalOracle oracle program).queries.length ≤ budget) :
    evalOracle oracle (limitProgram budget program) =
      ⟨some (evalOracle oracle program).value, (evalOracle oracle program).queries⟩ := by
  induction budget generalizing program with
  | zero =>
      cases program with
      | done value => rfl
      | ask query next => simp [evalOracle] at hbound
  | succ budget ih =>
      cases program with
      | done value => rfl
      | ask query next =>
          have htail : (evalOracle oracle (next (oracle query))).queries.length ≤ budget := by
            simpa [evalOracle] using hbound
          have heq := ih (next (oracle query)) htail
          simp only [limitProgram, evalOracle, heq]

/-- Agreement only on the uncapped reference trace recovers its value and
trace under a sufficient cap. The observed program is still capped even when
agreement fails. -/
theorem limitProgram_replay {κ α : Type} (reference observed : κ → Answer)
    (budget : Nat) (program : OracleProgram κ α)
    (hbound : (evalOracle reference program).queries.length ≤ budget)
    (agree : ∀ q ∈ (evalOracle reference program).queries, observed q = reference q) :
    evalOracle observed (limitProgram budget program) =
      ⟨some (evalOracle reference program).value, (evalOracle reference program).queries⟩ := by
  have hrun := evalOracle_replay reference observed program agree
  have hobserved : (evalOracle observed program).queries.length ≤ budget := by
    rw [hrun]
    exact hbound
  rw [limitProgram_exact observed budget program hobserved, hrun]

/-- A wrong value or a cap failure requires an error on the original exact
trace; no union over requests reached only after errors is needed. -/
theorem limitProgram_error_on_reference_trace {κ α : Type}
    (reference observed : κ → Answer) (budget : Nat) (program : OracleProgram κ α)
    (hbound : (evalOracle reference program).queries.length ≤ budget)
    (hbad : (evalOracle observed (limitProgram budget program)).value ≠
      some (evalOracle reference program).value) :
    ∃ q ∈ (evalOracle reference program).queries, observed q ≠ reference q := by
  have hexact := limitProgram_exact reference budget program hbound
  have hbadCap : (evalOracle observed (limitProgram budget program)).value ≠
      (evalOracle reference (limitProgram budget program)).value := by
    simpa only [hexact] using hbad
  obtain ⟨q, hq, he⟩ := oracle_error_on_reference_trace reference observed
    (limitProgram budget program) hbadCap
  exact ⟨q, by simpa only [hexact] using hq, he⟩

end BlobQueries
