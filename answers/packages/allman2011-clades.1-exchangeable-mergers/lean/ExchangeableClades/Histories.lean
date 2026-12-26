module

public import ExchangeableClades.Hierarchy
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

noncomputable section
open scoped BigOperators

namespace ExchangeableClades

variable {α : Type*} [DecidableEq α] [Fintype α] {r : ℕ}

theorem legal_selection_subset {s : Schedule α r} {h : History α r}
    (hh : Legal s h) (i : Fin r) : h.2 i ⊆ h.1 i.castSucc := by
  exact Finset.Subset.trans (hh.2.2 i).1 (Finset.filter_subset _ _)

theorem legal_refines {s : Schedule α r} {h : History α r}
    (hh : Legal s h) (i j : Fin (r + 1)) (hij : i ≤ j) :
    Refines (h.1 i) (h.1 j) := by
  have hstep (k : Fin r) : Refines (h.1 k.castSucc) (h.1 k.succ) := by
    rw [(hh.2.2 k).2.2]
    exact merger_refines _ _
  have hall : ∀ j : Fin (r + 1), ∀ i, i ≤ j → Refines (h.1 i) (h.1 j) := by
    intro j
    induction j using Fin.induction with
    | zero =>
        intro i hi
        have hi0 : i = 0 := le_antisymm hi (Fin.zero_le i)
        subst i
        exact refines_refl _
    | succ j ih =>
        intro i hij
        by_cases he : i = j.succ
        · subst i
          exact refines_refl _
        · have hle : i ≤ j.castSucc := by
            change i.val ≤ j.val
            have hval : i.val ≤ j.val + 1 := hij
            have hne : i.val ≠ j.val + 1 := by
              intro hv
              exact he (Fin.ext hv)
            omega
          exact refines_trans (ih i hle) (hstep j)
  exact hall j i hij

theorem legal_event_mem_next {s : Schedule α r} {h : History α r}
    (hh : Legal s h) (i : Fin r) (hi : h.2 i ≠ ∅) :
    unionBlocks (h.2 i) ∈ h.1 i.succ := by
  rw [(hh.2.2 i).2.2]
  simp [merge, hi]

theorem legal_event_nonempty {s : Schedule α r} {h : History α r}
    (hh : Legal s h) (i : Fin r) (hi : h.2 i ≠ ∅) :
    (unionBlocks (h.2 i)).Nonempty :=
  (hh.2.1 i.succ).1 _ (legal_event_mem_next hh i hi)

/-- Legality of the partition mergers proves the genealogy condition. -/
theorem legal_eventClades_laminar {s : Schedule α r} {h : History α r}
    (hh : Legal s h) : Laminar (eventClades h) := by
  have hf : Laminar (Finset.univ.biUnion h.1) :=
    refining_family_laminar h.1 hh.2.1 (legal_refines hh)
  have hsub : eventClades h ⊆ Finset.univ.biUnion h.1 := by
    intro C hC
    obtain ⟨hne, hC⟩ := Finset.mem_erase.mp hC
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
    have hi : h.2 i ≠ ∅ := by
      intro he
      exact hne (by simp [unionBlocks, he])
    exact Finset.mem_biUnion.mpr ⟨i.succ, Finset.mem_univ _, legal_event_mem_next hh i hi⟩
  intro A hA B hB
  exact hf A (hsub hA) B (hsub hB)

/-- A nonempty merger-created block cannot occur at two different events. -/
theorem legal_events_distinct {s : Schedule α r} {h : History α r}
    (hh : Legal s h) {i j : Fin r} (hij : i < j)
    (hi : h.2 i ≠ ∅) (hj : h.2 j ≠ ∅) :
    unionBlocks (h.2 i) ≠ unionBlocks (h.2 j) := by
  have hij' : i.succ ≤ j.castSucc := by
    change i.val + 1 ≤ j.val
    have hv : i.val < j.val := hij
    omega
  obtain ⟨B, hB, hCB⟩ := legal_refines hh i.succ j.castSucc hij'
    _ (legal_event_mem_next hh i hi)
  have hjcard : 2 ≤ (h.2 j).card := (hh.2.2 j).2.1.resolve_left hj
  intro heq
  apply merged_not_subset_old (hh.2.1 j.castSucc)
    (legal_selection_subset hh j) hjcard hB
  simpa only [← heq] using hCB

theorem legal_event_injective_on {s : Schedule α r} {h : History α r}
    (hh : Legal s h) :
    Set.InjOn (fun i => unionBlocks (h.2 i)) {i | h.2 i ≠ ∅} := by
  intro i hi j hj he
  rcases lt_trichotomy i j with hij | hij | hji
  · exact False.elim (legal_events_distinct hh hij hi hj he)
  · exact hij
  · exact False.elim (legal_events_distinct hh hji hj hi he.symm)

/-- Event rewards equal actual clade counts: multiple mergers create one clade each,
and legal histories never count that clade twice. -/
theorem eventScore_eq_sharedClades {s : Schedule α r} {h : History α r}
    (hh : Legal s h) (a b : α) :
    eventScore h a b = (sharedClades (eventClades h) a b : ℝ) := by
  classical
  let K : Finset (Fin r) := Finset.univ.filter
    (fun i => a ∈ unionBlocks (h.2 i) ∧ b ∈ unionBlocks (h.2 i))
  have hK : (eventClades h).filter (fun C => a ∈ C ∧ b ∈ C) =
      K.image (fun i => unionBlocks (h.2 i)) := by
    ext C
    simp only [eventClades, K, Finset.mem_filter, Finset.mem_erase,
      Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hne, i, rfl⟩, ha, hb⟩
      exact ⟨i, ⟨ha, hb⟩, rfl⟩
    · rintro ⟨i, ⟨ha, hb⟩, rfl⟩
      exact ⟨⟨by intro he; simpa [he] using ha, i, rfl⟩, ha, hb⟩
  have hinj : Set.InjOn (fun i => unionBlocks (h.2 i)) K := by
    intro i hi j hj he
    apply legal_event_injective_on hh ?_ ?_ he
    · intro he
      have ha := (Finset.mem_filter.mp hi).2.1
      simpa [unionBlocks, he] using ha
    · intro he
      have ha := (Finset.mem_filter.mp hj).2.1
      simpa [unionBlocks, he] using ha
  rw [sharedClades, hK, Finset.card_image_of_injOn hinj]
  simp [eventScore, K, Finset.sum_boole]

end ExchangeableClades
