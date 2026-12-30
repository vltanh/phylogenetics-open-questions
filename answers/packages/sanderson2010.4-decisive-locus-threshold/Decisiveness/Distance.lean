import Decisiveness.Cuts

/-! Transfer the ordinary separation criterion, applied to arbitrary
subprofiles, to its exact distance version. For tree restrictions the
input criterion is the published Steel--Sanderson theorem. -/
namespace Decisiveness

variable {L A B : Type*} (disagrees : A → L → Prop) (crosses : B → L → Prop)

/-- A ranges over pairs of distinct trees and B over four-partitions. -/
def SeparationCriterion : Prop :=
  ∀ keep : L → Prop,
    (∀ a, ∃ l, keep l ∧ disagrees a l) ↔ (∀ b, ∃ l, keep l ∧ crosses b l)

theorem subordinate_supports (h : SeparationCriterion disagrees crosses) :
    (∀ a, ∃ b, ∀ l, crosses b l → disagrees a l) ∧
    (∀ b, ∃ a, ∀ l, disagrees a l → crosses b l) := by
  classical
  constructor
  · intro a
    by_contra! bad
    choose idx hc hn using bad
    obtain ⟨l, no, yes⟩ := (h (fun l => ¬ disagrees a l)).mpr
      (fun b => ⟨idx b, hn b, hc b⟩) a
    exact no yes
  · intro b
    by_contra! bad
    choose idx hd hn using bad
    obtain ⟨l, no, yes⟩ := (h (fun l => ¬ crosses b l)).mp
      (fun a => ⟨idx a, hn a, hd a⟩) b
    exact no yes

theorem distance_cut_iff (h : SeparationCriterion disagrees crosses)
    (S : Finset L) (r : ℕ) :
    (∀ a, r ≤ countOn S (disagrees a)) ↔ (∀ b, r ≤ countOn S (crosses b)) := by
  classical
  obtain ⟨toCut, toPair⟩ := subordinate_supports disagrees crosses h
  constructor
  · intro d b
    obtain ⟨a, sub⟩ := toPair b
    exact (d a).trans (Finset.card_le_card (Finset.monotone_filter_right S sub))
  · intro d a
    obtain ⟨b, sub⟩ := toCut a
    exact (d b).trans (Finset.card_le_card (Finset.monotone_filter_right S sub))

end Decisiveness
