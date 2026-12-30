module

public import BlobQueries.TraceReplay
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

noncomputable section

namespace BlobQueries.Consensus

open Finset

variable {α H : Type} [DecidableEq α]

/-- `lem:cover` Each counterexample forces its pair to occur in the reference trace. -/
theorem pair_cover_bound {β : Type} (X : Finset α)
    (program : OracleProgram (QuartetRequest α) β) (O : QuartetRequest α → Answer)
    (h : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → ∃ O' : QuartetRequest α → Answer,
      (evalOracle O' program).value ≠ (evalOracle O program).value ∧
        ∀ q, O' q ≠ O q → a ∈ [q.a,q.b,q.c,q.d] ∧ b ∈ [q.a,q.b,q.c,q.d]) :
    X.card * X.card - X.card ≤ 12 * (evalOracle O program).queries.length := by
  let qs := (evalOracle O program).queries
  let pairs (q : QuartetRequest α) := [q.a,q.b,q.c,q.d].toFinset.offDiag
  have hs : X.offDiag ⊆ qs.toFinset.biUnion pairs := by
    rintro ⟨a,b⟩ hmem
    obtain ⟨ha,hb,hab⟩ := mem_offDiag.mp hmem
    obtain ⟨O',hdiff,hpair⟩ := h a ha b hb hab
    obtain ⟨q,hq,he⟩ := oracle_error_on_reference_trace O O' program hdiff
    obtain ⟨hqa,hqb⟩ := hpair q he
    exact mem_biUnion.mpr ⟨q,List.mem_toFinset.mpr hq,
      mem_offDiag.mpr ⟨List.mem_toFinset.mpr hqa,List.mem_toFinset.mpr hqb,hab⟩⟩
  have hcard (q : QuartetRequest α) : (pairs q).card ≤ 12 := by
    have hc := List.toFinset_card_le [q.a,q.b,q.c,q.d]
    change [q.a,q.b,q.c,q.d].toFinset.card ≤ 4 at hc
    unfold pairs
    rw [offDiag_card]
    have := Nat.mul_le_mul_left [q.a,q.b,q.c,q.d].toFinset.card hc
    omega
  have hc := ((card_le_card hs).trans card_biUnion_le).trans
    (sum_le_card_nsmul qs.toFinset (fun q => (pairs q).card) 12 (fun q _ => hcard q))
  rw [offDiag_card, Nat.nsmul_eq_mul, Nat.mul_comm _ 12] at hc
  exact hc.trans (Nat.mul_le_mul_left _ qs.toFinset_card_le)

end BlobQueries.Consensus
