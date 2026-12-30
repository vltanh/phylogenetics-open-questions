module

public import BlobQueries.ReconstructDefs
public import BlobQueries.CFDefs

@[expose] public section

noncomputable section

namespace BlobQueries.Consensus

open Finset

variable {α H : Type} [DecidableEq α]

/-- Abort before an invalid request or a request beyond the cap. -/
def guarded {β : Type} : ℕ → OracleProgram (QuartetRequest α) β →
    OracleProgram (QuartetRequest α) (Option β)
  | _, .done v => .done (some v)
  | 0, .ask _ _ => .done none
  | k + 1, .ask q next =>
    if [q.a, q.b, q.c, q.d].Nodup then
      .ask q (fun a => guarded k (next a))
    else .done none

variable [Policy α]

def estimate (r s : α) (xs : List α) :=
  guarded (budget (xs.length + 2)) (reconstruct r s xs)

/-- The strict-cut concordance patterns on valid requests. -/
structure Strict (F : H → Tree α) (p : QuartetRequest α → ConcordanceFactors) : Prop where
  first : ∀ q : QuartetRequest α, q.Valid → (p q 1 = p q 2 ∧ p q 0 ≠ p q 1 ↔ Quartet F q.a q.b q.c q.d)
  second : ∀ q : QuartetRequest α, q.Valid → (p q 0 = p q 2 ∧ p q 0 ≠ p q 1 ↔ Quartet F q.a q.c q.b q.d)
  third : ∀ q : QuartetRequest α, q.Valid → (p q 0 = p q 1 ∧ p q 0 ≠ p q 2 ↔ Quartet F q.a q.d q.b q.c)

def reference (p : QuartetRequest α → ConcordanceFactors) (r s : α) (xs : List α) :=
  (evalOracle (fun q => exactCF (p q)) (reconstruct r s xs)).queries

end BlobQueries.Consensus
