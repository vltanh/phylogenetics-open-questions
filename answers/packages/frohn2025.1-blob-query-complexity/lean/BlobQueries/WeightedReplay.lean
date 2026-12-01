module

public import BlobQueries.CFDecoder
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

noncomputable section

namespace BlobQueries

open scoped BigOperators

theorem eventMass_nonneg {Ω : Type} [Fintype Ω] (weight : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ weight ω) (event : Ω → Bool) : 0 ≤ eventMass weight event := by
  apply Finset.sum_nonneg
  intro ω _
  cases h : event ω <;> simp [h, hw ω]

theorem eventMass_mono {Ω : Type} [Fintype Ω] (weight : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ weight ω) (p q : Ω → Bool)
    (hsub : ∀ ω, p ω = true → q ω = true) :
    eventMass weight p ≤ eventMass weight q := by
  apply Finset.sum_le_sum
  intro ω _
  cases hp : p ω with
  | false => cases hq : q ω <;> simp [hp, hq, hw ω]
  | true => simp [hp, hsub ω hp]

theorem eventMass_or_le {Ω : Type} [Fintype Ω] (weight : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ weight ω) (p q : Ω → Bool) :
    eventMass weight (fun ω => p ω || q ω) ≤ eventMass weight p + eventMass weight q := by
  unfold eventMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro ω _
  cases hp : p ω <;> cases hq : q ω <;> simp [hp, hq] <;> linarith [hw ω]

/-- The weighted finite union bound does not require independence of events. -/
theorem eventMass_any_le_sum {Ω κ : Type} [Fintype Ω] (weight : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ weight ω) (queries : List κ) (error : Ω → κ → Bool) :
    eventMass weight (fun ω => queries.any (error ω)) ≤
      (queries.map (fun q => eventMass weight (fun ω => error ω q))).sum := by
  induction queries with
  | nil => simp [eventMass]
  | cons q rest ih =>
    simp only [List.any_cons, List.map_cons, List.sum_cons]
    exact le_trans (eventMass_or_le weight hw (fun ω => error ω q)
      (fun ω => rest.any (error ω))) (add_le_add le_rfl ih)

/-- Adaptive program failure is bounded by the sum of error probabilities on
the deterministic exact trace, even when every answer reuses the same data. -/
theorem oracle_failure_mass_le_sum {Ω κ α : Type} [Fintype Ω] [DecidableEq α]
    (weight : Ω → ℝ) (hw : ∀ ω, 0 ≤ weight ω)
    (reference : κ → Answer) (observed : Ω → κ → Answer)
    (program : OracleProgram κ α) :
    eventMass weight (fun ω => decide ((evalOracle (observed ω) program).value ≠
      (evalOracle reference program).value)) ≤
      ((evalOracle reference program).queries.map (fun q =>
        eventMass weight (fun ω => decide (observed ω q ≠ reference q)))).sum := by
  apply le_trans (b := eventMass weight (fun ω =>
    (evalOracle reference program).queries.any
      (fun q => decide (observed ω q ≠ reference q))))
  · apply eventMass_mono weight hw
    intro ω hbad
    obtain ⟨q, hq, he⟩ := oracle_error_on_reference_trace reference (observed ω)
      program (of_decide_eq_true hbad)
    exact List.any_eq_true.mpr ⟨q, hq, by simp [he]⟩
  · exact eventMass_any_le_sum weight hw (evalOracle reference program).queries
      (fun ω q => decide (observed ω q ≠ reference q))

private theorem real_map_sum_le_length_mul {κ : Type} (queries : List κ)
    (cost : κ → ℝ) (bound : ℝ) (hbound : ∀ q ∈ queries, cost q ≤ bound) :
    (queries.map cost).sum ≤ (queries.length : ℝ) * bound := by
  induction queries with
  | nil => simp
  | cons q rest ih =>
    have hq := hbound q (by simp)
    have hr := ih (fun x hx => hbound x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul]
    linarith

/-- A per-request error bound multiplies by the length of the exact trace. -/
theorem oracle_failure_mass_le_product {Ω κ α : Type} [Fintype Ω] [DecidableEq α]
    (weight : Ω → ℝ) (hw : ∀ ω, 0 ≤ weight ω)
    (reference : κ → Answer) (observed : Ω → κ → Answer)
    (program : OracleProgram κ α) (bound : ℝ)
    (hbound : ∀ q ∈ (evalOracle reference program).queries,
      eventMass weight (fun ω => decide (observed ω q ≠ reference q)) ≤ bound) :
    eventMass weight (fun ω => decide ((evalOracle (observed ω) program).value ≠
      (evalOracle reference program).value)) ≤
      ((evalOracle reference program).queries.length : ℝ) * bound := by
  exact le_trans (oracle_failure_mass_le_sum weight hw reference observed program)
    (real_map_sum_le_length_mul (evalOracle reference program).queries
      (fun q => eventMass weight (fun ω => decide (observed ω q ≠ reference q))) bound hbound)

end BlobQueries
