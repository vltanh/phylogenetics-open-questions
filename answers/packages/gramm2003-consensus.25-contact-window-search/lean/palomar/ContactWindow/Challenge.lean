module

public import ContactWindow.Defs

@[expose] public section

namespace ContactWindow

open Finset
open scoped Classical

theorem overlap_iff_windows (G H : ContactMap) (M : ℕ)
    (hG : Valid G) (hH : Valid H) (hGi : NoIsolates G) (hHi : NoIsolates H)
    (_hMG : M ≤ G.contacts.card) (_hMH : M ≤ H.contacts.card) :
    OverlapAtLeast G H M ↔
      ∃ X : Finset ContactMatch, X.card = M ∧ PairwiseCompatible X ∧
        ∀ c ∈ X, Candidate G H M c := by
  sorry

theorem window_card_bound (G H : ContactMap) (M : ℕ) (e : Contact)
    (X : Finset ContactMatch) (h : ∀ c ∈ X, c.1 = e ∧ Candidate G H M c) :
    X.card ≤ (2 * ((G.contacts.card - M) + (H.contacts.card - M)) + 1) ^ 2 := by
  sorry

theorem retained_iff_cover {r : ℕ} (f : Slot r → ContactMatch) (h : ℕ) :
    (∃ X : Finset (Slot r), Retained f X ∧ r - h ≤ X.card) ↔
      ∃ Y : Finset (Slot r), SlotCover f Y ∧ Y.card ≤ r + h := by
  sorry

theorem slot_lp_value {r : ℕ} (f : Slot r → ContactMatch) :
    (∃ x : Slot r → ℚ, FractionalCover f x ∧ (∑ u, x u) = (r : ℚ)) ∧
      ∀ x : Slot r → ℚ, FractionalCover f x → (r : ℚ) ≤ ∑ u, x u := by
  sorry

theorem grid_contacts_sparse_and_mixed (L k : ℕ) (hL : 2 * k + 2 ≤ L) :
    (∀ e ∈ gridContacts L, ∀ f ∈ gridContacts L, e ≠ f →
      e.1 + 2 * k < f.1 ∨ f.1 + 2 * k < e.1 ∨
        e.2 + 2 * k < f.2 ∨ f.2 + 2 * k < e.2) ∧
    (∃ e ∈ gridContacts L, ∃ f ∈ gridContacts L,
      e.1 < f.1 ∧ f.1 < e.2 ∧ e.2 < f.2) ∧
    (∃ e ∈ gridContacts L, ∃ f ∈ gridContacts L,
      e.1 < f.1 ∧ f.1 < f.2 ∧ f.2 < e.2) := by
  sorry

end ContactWindow
