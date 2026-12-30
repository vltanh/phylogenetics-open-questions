module

public import MinimumRealization.Defs

public noncomputable section

namespace MinimumRealizationChallenge

open MinimumRealization

theorem dagSupportBound {X : Type} [Fintype X] [DecidableEq X] {R : Constraints X}
    (hR : Valid R) (h : ∃ b, Budget R .dag b) :
    Budget R .dag (Fintype.card X + pairCount R) := by
  sorry

theorem networkSupportBound {X : Type} [Fintype X] [DecidableEq X] {R : Constraints X}
    (hR : Valid R) (h : ∃ b, Budget R .network b) :
    Budget R .network (Fintype.card X + pairCount R + 1) := by
  sorry

theorem extractColoring {n m : ℕ} {H : SimpleGraph (Fin n)} (hH : NoIsolates H)
    (M : Model (Fin n × Bool) m) (hM : Realizes M (graphRelation H)) :
    Colorable H (m - (2*n+1)) := by
  sorry

theorem coloredTree {n k : ℕ} {H : SimpleGraph (Fin n)} (hH : NoIsolates H)
    (hc : Colorable H k) : Budget (graphRelation H) .tree (2*n+k+1) := by
  sorry

theorem exactChromaticValue {n c : ℕ} {H : SimpleGraph (Fin n)}
    (hH : NoIsolates H) (hc : Chromatic H c) (kind : Kind) :
    Minimum (graphRelation H) kind (2*n+c+1) := by
  sorry

theorem fixedBudgetTransfer {n k : ℕ} {H : SimpleGraph (Fin n)}
    (hH : NoIsolates H) (kind : Kind) :
    Budget (graphRelation H) kind (2*n+k+1) ↔ Colorable H k := by
  sorry

theorem saturationIff {X : Type} [DecidableEq X] {m : ℕ}
    {R : Constraints X} (hR : Valid R) (A : Names X m) (ha : Admissible A R) :
    Accepts R A ↔ FixedWitness R A := by
  sorry

end MinimumRealizationChallenge
