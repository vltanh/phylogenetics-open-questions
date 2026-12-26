module

public import BlobQueries.CountedDefs

@[expose] public section

namespace BlobQueries

/-- Agreement is needed only on the reference execution's requests. The observed
execution then has exactly the same returned value and the same request trace. -/
theorem evalOracle_replay {κ α : Type} (reference observed : κ → Answer)
    (program : OracleProgram κ α) :
    (∀ q ∈ (evalOracle reference program).queries, observed q = reference q) →
    evalOracle observed program = evalOracle reference program := by
  induction program with
  | done value =>
      intro _
      rfl
  | ask query next ih =>
      intro agree
      have hquery : observed query = reference query :=
        agree query (by simp [evalOracle])
      have htail : ∀ q ∈ (evalOracle reference (next (reference query))).queries,
          observed q = reference q := by
        intro q hq
        exact agree q (by simp [evalOracle, hq])
      have heq := ih (reference query) htail
      simp only [evalOracle, hquery, heq]

/-- A wrong output requires an erroneous answer on the fixed reference trace,
even when the observed oracle chooses subsequent requests adaptively. -/
theorem oracle_error_on_reference_trace {κ α : Type}
    (reference observed : κ → Answer) (program : OracleProgram κ α)
    (hbad : (evalOracle observed program).value ≠
      (evalOracle reference program).value) :
    ∃ q ∈ (evalOracle reference program).queries, observed q ≠ reference q := by
  apply Classical.byContradiction
  intro hnone
  apply hbad
  apply congrArg OracleRun.value
  apply evalOracle_replay reference observed program
  intro q hq
  exact Classical.byContradiction (fun hne => hnone ⟨q, hq, hne⟩)

private theorem countP_or_le {Ω : Type} (samples : List Ω) (p q : Ω → Bool) :
    samples.countP (fun ω => p ω || q ω) ≤ samples.countP p + samples.countP q := by
  induction samples with
  | nil => simp
  | cons ω rest ih =>
      cases hp : p ω <;> cases hq : q ω <;>
        simp [hp, hq] at * <;> omega

/-- The elementary finite union bound, allowing repeated requests and arbitrary
dependence between the error indicators at different requests. -/
theorem countP_any_le_sum {Ω κ : Type} (samples : List Ω) (queries : List κ)
    (error : Ω → κ → Bool) :
    samples.countP (fun ω => queries.any (error ω)) ≤
      (queries.map (fun q => samples.countP (fun ω => error ω q))).sum := by
  induction queries with
  | nil => simp
  | cons q rest ih =>
      simp only [List.any_cons, List.map_cons, List.sum_cons]
      exact Nat.le_trans (countP_or_le samples (fun ω => error ω q)
        (fun ω => rest.any (error ω))) (Nat.add_le_add_left ih _)

/-- Finite-sample failures of a complete adaptive program are bounded using only
the requests on the exact reference execution. The same sample may determine
every oracle answer; no independence of request errors is required. -/
theorem oracle_failure_count_le_sum {Ω κ α : Type} [DecidableEq α]
    (reference : κ → Answer) (observed : Ω → κ → Answer)
    (program : OracleProgram κ α) (samples : List Ω) :
    samples.countP (fun ω => decide ((evalOracle (observed ω) program).value ≠
      (evalOracle reference program).value)) ≤
      ((evalOracle reference program).queries.map (fun q =>
        samples.countP (fun ω => decide (observed ω q ≠ reference q)))).sum := by
  apply Nat.le_trans (m := samples.countP (fun ω =>
    (evalOracle reference program).queries.any
      (fun q => decide (observed ω q ≠ reference q))))
  · apply List.countP_mono_left
    intro ω _ hbad
    have hbad' : (evalOracle (observed ω) program).value ≠
        (evalOracle reference program).value := of_decide_eq_true hbad
    obtain ⟨q, hq, he⟩ := oracle_error_on_reference_trace reference (observed ω)
      program hbad'
    exact List.any_eq_true.mpr ⟨q, hq, by simp [he]⟩
  · exact countP_any_le_sum samples (evalOracle reference program).queries
      (fun ω q => decide (observed ω q ≠ reference q))

private theorem map_sum_le_length_mul {κ : Type} (queries : List κ)
    (cost : κ → Nat) (K : Nat) (hK : ∀ q ∈ queries, cost q ≤ K) :
    (queries.map cost).sum ≤ queries.length * K := by
  induction queries with
  | nil => simp
  | cons q rest ih =>
      have hq := hK q (by simp)
      have hr := ih (fun x hx => hK x (by simp [hx]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega

/-- If every request on the reference trace fails on at most `K` samples, the
whole adaptive program fails on at most trace-length times `K` samples. -/
theorem oracle_failure_count_le_product {Ω κ α : Type} [DecidableEq α]
    (reference : κ → Answer) (observed : Ω → κ → Answer)
    (program : OracleProgram κ α) (samples : List Ω) (K : Nat)
    (hK : ∀ q ∈ (evalOracle reference program).queries,
      samples.countP (fun ω => decide (observed ω q ≠ reference q)) ≤ K) :
    samples.countP (fun ω => decide ((evalOracle (observed ω) program).value ≠
      (evalOracle reference program).value)) ≤
      (evalOracle reference program).queries.length * K := by
  exact Nat.le_trans (oracle_failure_count_le_sum reference observed program samples)
    (map_sum_le_length_mul (evalOracle reference program).queries
      (fun q => samples.countP (fun ω => decide (observed ω q ≠ reference q))) K hK)

end BlobQueries
