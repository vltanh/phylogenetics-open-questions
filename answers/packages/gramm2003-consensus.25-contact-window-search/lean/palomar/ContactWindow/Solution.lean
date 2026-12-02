module

public import ContactWindow.Results

/-! Draft wrappers for the five Challenge targets. -/
public section

namespace ContactWindowChallenge

open ContactWindow

open scoped BigOperators

/-- Lemma 1. Exactly the prescribed score can be witnessed by compatible candidates. -/
theorem overlap_iff_windows (G H : ContactMap) (M : ℕ)
    (hG : Valid G) (hH : Valid H) (hGi : NoIsolates G) (hHi : NoIsolates H)
    (hMG : M ≤ G.contacts.card) (hMH : M ≤ H.contacts.card) :
    OverlapAtLeast G H M ↔
      ∃ X : Finset ContactMatch, X.card = M ∧ PairwiseCompatible X ∧
        ∀ c ∈ X, Candidate G H M c := by
  exact ContactWindow.overlap_iff_windows G H M hG hH hGi hHi hMG hMH

/-- The window supports at most a product of the two coordinate widths. -/
theorem window_card_bound (G H : ContactMap) (M : ℕ) (e : Contact)
    (X : Finset ContactMatch) (h : ∀ c ∈ X, c.1 = e ∧ Candidate G H M c) :
    X.card ≤ (2 * ((G.contacts.card - M) + (H.contacts.card - M)) + 1) ^ 2 := by
  exact ContactWindow.window_card_bound G H M e X h

/-- Lemma 2, integral part. Complements turn retained slots into covers and conversely. -/
theorem retained_iff_cover {r : ℕ} (f : Slot r → ContactMatch) (h : ℕ) :
    (∃ X : Finset (Slot r), Retained f X ∧ r - h ≤ X.card) ↔
      ∃ Y : Finset (Slot r), SlotCover f Y ∧ Y.card ≤ r + h := by
  exact ContactWindow.retained_iff_cover f h

/-- Lemma 2, fractional part. The r disjoint slot edges give an attained LP optimum r. -/
theorem slot_lp_value {r : ℕ} (f : Slot r → ContactMatch) :
    (∃ x : Slot r → ℚ, FractionalCover f x ∧ (∑ u, x u) = (r : ℚ)) ∧
      ∀ x : Slot r → ℚ, FractionalCover f x → (r : ℚ) ≤ ∑ u, x u := by
  exact ContactWindow.slot_lp_value f

/-- The mixed crossing and nesting example is sparse in contact windows. -/
theorem grid_contacts_sparse_and_mixed (L k : ℕ) (hL : 2 * k + 2 ≤ L) :
    (∀ e ∈ gridContacts L, ∀ f ∈ gridContacts L, e ≠ f →
      e.1 + 2 * k < f.1 ∨ f.1 + 2 * k < e.1 ∨
        e.2 + 2 * k < f.2 ∨ f.2 + 2 * k < e.2) ∧
    (∃ e ∈ gridContacts L, ∃ f ∈ gridContacts L,
      e.1 < f.1 ∧ f.1 < e.2 ∧ e.2 < f.2) ∧
    (∃ e ∈ gridContacts L, ∃ f ∈ gridContacts L,
      e.1 < f.1 ∧ f.1 < f.2 ∧ f.2 < e.2) := by
  exact ContactWindow.grid_contacts_sparse_and_mixed L k hL

end ContactWindowChallenge
