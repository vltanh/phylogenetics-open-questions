module
public import RankBase

@[expose] public section
namespace QuartetPenalty
open Finset

def fourLoss (p:ℚ) (observed:Fin 3):Option (Fin 3)→ℚ
  | none=>p
  | some resolved=>if observed=resolved then 0 else 1

/-- Two agreeing resolutions cost zero. For two different resolutions a strict
choice incurs at least one mistake, while abstention costs 2p. -/
theorem two_input_optimal {Q:Type*} (p:ℚ) (hp:1≤2*p) (rows:Finset Q) (A B:Q→Fin 3)
    (output:Q→Option (Fin 3)) :
    (∑q∈rows,(fourLoss p (A q) (some (A q))+fourLoss p (B q) (some (A q)))) ≤
    ∑q∈rows,(fourLoss p (A q) (output q)+fourLoss p (B q) (output q)) := by
  apply sum_le_sum; intro q _
  cases h:output q with
  | none => simp [fourLoss];split_ifs <;> linarith
  | some r => simp [fourLoss];split_ifs <;> grind

theorem zero_star {Q I:Type*} (rows:Finset Q) (votes:Finset I) (A:I→Q→Fin 3)
    (output:Q→Option (Fin 3)):
    (∑q∈rows,∑i∈votes,fourLoss 0 (A i q) none)=0 ∧
    0≤∑q∈rows,∑i∈votes,fourLoss 0 (A i q) (output q):=by
  constructor
  · simp [fourLoss]
  · apply sum_nonneg;intro q _;apply sum_nonneg;intro i _
    cases output q <;> simp [fourLoss];split_ifs <;> norm_num

end QuartetPenalty
