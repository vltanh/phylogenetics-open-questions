import BreakpointTree.Defs

set_option autoImplicit false

open BreakpointTree
open scoped BigOperators

namespace BreakpointTreeChallenge

variable {A : Type*} [DecidableEq A]

private lemma loss_add_common (s t : Finset A) :
    loss s t + (s ∩ t).card = s.card := by
  exact Finset.card_sdiff_add_card_inter s t

/-- Losing at most one net common adjacency compensates for one fewer available edge. -/
theorem projection_bound (beforeFirst beforeSecond afterFirst afterSecond : Finset A)
    (hsize : afterFirst.card + 1 = beforeFirst.card)
    (hcommon : (beforeFirst ∩ beforeSecond).card ≤ (afterFirst ∩ afterSecond).card + 1) :
    loss afterFirst afterSecond ≤ loss beforeFirst beforeSecond := by
  have hb := loss_add_common beforeFirst beforeSecond
  have ha := loss_add_common afterFirst afterSecond
  omega

/-- A unit increase of both the available and shared adjacencies preserves distance. -/
theorem expansion_preserves_loss (beforeFirst beforeSecond afterFirst afterSecond : Finset A)
    (hsize : afterFirst.card = beforeFirst.card + 1)
    (hcommon : (afterFirst ∩ afterSecond).card = (beforeFirst ∩ beforeSecond).card + 1) :
    loss afterFirst afterSecond = loss beforeFirst beforeSecond := by
  have hb := loss_add_common beforeFirst beforeSecond
  have ha := loss_add_common afterFirst afterSecond
  omega

/-- Injective relinking followed by inserting the same fresh adjacency preserves loss. -/
theorem relinking_preserves_loss {B : Type*} [DecidableEq B]
    (relink : A ↪ B) (fresh : B) (first second : Finset A)
    (hfirst : fresh ∉ first.map relink) (_hsecond : fresh ∉ second.map relink) :
    loss (insert fresh (first.map relink)) (insert fresh (second.map relink)) =
      loss first second := by
  have hdiff : insert fresh (first.map relink) \ insert fresh (second.map relink) =
      first.map relink \ second.map relink := by
    ext x
    by_cases hx : x = fresh <;> simp [hx, hfirst]
  unfold loss
  rw [hdiff, ← Finset.map_sdiff, Finset.card_map]

/-- Charge each missing reference adjacency to an edge on which it disappears. -/
theorem reference_budget {E : Type*} [Fintype E] [DecidableEq E]
    (missing : Finset A) (parent child : E → Finset A)
    (hcharge : ∀ x ∈ missing, ∃ e, x ∈ parent e \ child e) :
    missing.card ≤ ∑ e : E, loss (parent e) (child e) := by
  have hcover : missing ⊆ Finset.univ.biUnion (fun e : E => parent e \ child e) := by
    intro x hx
    obtain ⟨e, he⟩ := hcharge x hx
    exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, he⟩
  exact (Finset.card_le_card hcover).trans (Finset.card_biUnion_le ..)

/-- Along an edge path from a present reference adjacency to its absence, some edge loses it. -/
theorem path_loses_reference {V : Type*}
    (adj : V → Finset A) (x : A) (start : V) (rest : List V)
    (hstart : x ∈ adj start) (hfinish : x ∉ adj (rest.getLastD start)) :
    ∃ e ∈ (start :: rest).zip rest, x ∈ adj e.1 \ adj e.2 := by
  induction rest generalizing start with
  | nil => exact (hfinish hstart).elim
  | cons next remaining ih =>
    by_cases hnext : x ∈ adj next
    · obtain ⟨e, hpath, he⟩ := ih next hnext (by simpa only [List.getLastD_cons] using hfinish)
      exact ⟨e, by simp [hpath], he⟩
    · exact ⟨(start, next), by simp, Finset.mem_sdiff.mpr ⟨hstart, hnext⟩⟩

/-- The subset-message representation has the same thresholds as the direct message. -/
theorem subset_message_threshold {H : Type*}
    (adj : H → Finset A) (f : H → ℤ) (count k : ℤ) (parent : Finset A) :
    (∃ child, messageCost adj f count parent child ≤ k) ↔
      ∃ S ⊆ parent, ∃ child, S ⊆ adj child ∧ f child + count - S.card ≤ k := by
  constructor
  · rintro ⟨child, hc⟩
    exact ⟨adj child ∩ parent, Finset.inter_subset_right, child, Finset.inter_subset_left, hc⟩
  · rintro ⟨S, hs, child, ha, hc⟩
    have hcard := Finset.card_le_card (Finset.subset_inter ha hs)
    exact ⟨child, by unfold messageCost; omega⟩

/-- A witness for a minimizing subset attains the original message minimum. -/
theorem subset_witness_minimizes {H : Type*}
    (adj : H → Finset A) (f : H → ℤ) (count z : ℤ) (parent selected : Finset A)
    (chosen : H) (hs : selected ⊆ parent) (ha : selected ⊆ adj chosen)
    (hz : z = f chosen + count - selected.card)
    (hmin : ∀ (S : Finset A) (child : H), S ⊆ parent → S ⊆ adj child →
      z ≤ f child + count - S.card) :
    messageCost adj f count parent chosen = z ∧
      ∀ child, z ≤ messageCost adj f count parent child := by
  have hl (child : H) : z ≤ messageCost adj f count parent child :=
    hmin (adj child ∩ parent) child Finset.inter_subset_right Finset.inter_subset_left
  have hu := Finset.card_le_card (Finset.subset_inter ha hs)
  refine ⟨le_antisymm ?_ (hl chosen), hl⟩
  unfold messageCost
  omega

end BreakpointTreeChallenge
