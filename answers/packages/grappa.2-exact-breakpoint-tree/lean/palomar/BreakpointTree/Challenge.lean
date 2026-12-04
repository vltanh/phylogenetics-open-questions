import BreakpointTree.Defs

open BreakpointTree
open scoped BigOperators

namespace BreakpointTreeChallenge

variable {A : Type*} [DecidableEq A]

theorem projection_bound (beforeFirst beforeSecond afterFirst afterSecond : Finset A)
    (hsize : afterFirst.card + 1 = beforeFirst.card)
    (hcommon : (beforeFirst ∩ beforeSecond).card ≤ (afterFirst ∩ afterSecond).card + 1) :
    loss afterFirst afterSecond ≤ loss beforeFirst beforeSecond := by
  sorry

theorem expansion_preserves_loss (beforeFirst beforeSecond afterFirst afterSecond : Finset A)
    (hsize : afterFirst.card = beforeFirst.card + 1)
    (hcommon : (afterFirst ∩ afterSecond).card = (beforeFirst ∩ beforeSecond).card + 1) :
    loss afterFirst afterSecond = loss beforeFirst beforeSecond := by
  sorry

theorem reference_budget {E : Type*} [Fintype E] [DecidableEq E]
    (missing : Finset A) (parent child : E → Finset A)
    (hcharge : ∀ x ∈ missing, ∃ e, x ∈ parent e \ child e) :
    missing.card ≤ ∑ e : E, loss (parent e) (child e) := by
  sorry

theorem subset_message_threshold {H : Type*}
    (adj : H → Finset A) (f : H → ℤ) (count k : ℤ) (parent : Finset A) :
    (∃ child, messageCost adj f count parent child ≤ k) ↔
      ∃ S ⊆ parent, ∃ child, S ⊆ adj child ∧ f child + count - S.card ≤ k := by
  sorry

theorem subset_witness_minimizes {H : Type*}
    (adj : H → Finset A) (f : H → ℤ) (count z : ℤ) (parent selected : Finset A)
    (chosen : H) (hs : selected ⊆ parent) (ha : selected ⊆ adj chosen)
    (hz : z = f chosen + count - selected.card)
    (hmin : ∀ (S : Finset A) (child : H), S ⊆ parent → S ⊆ adj child →
      z ≤ f child + count - S.card) :
    messageCost adj f count parent chosen = z ∧
      ∀ child, z ≤ messageCost adj f count parent child := by
  sorry

end BreakpointTreeChallenge
