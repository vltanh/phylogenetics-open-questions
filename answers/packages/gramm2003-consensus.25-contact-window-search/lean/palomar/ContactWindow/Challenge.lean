module

public import Mathlib

/-! A contact is an edge of a finite ordered graph. A partial increasing
bijection preserves a contact when it maps its endpoints to another contact.
The targets encode the exact candidate restriction and the graph on two slots per contact. -/
@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace ContactWindow

abbrev Contact := ℕ × ℕ
abbrev EndpointMatch := ℕ × ℕ
abbrev ContactMatch := Contact × Contact

structure ContactMap where
  numVertices : ℕ
  contacts : Finset Contact

def Valid (G : ContactMap) : Prop :=
  ∀ e ∈ G.contacts, e.1 < e.2 ∧ e.2 < G.numVertices

def NoIsolates (G : ContactMap) : Prop :=
  ∀ i < G.numVertices, ∃ e ∈ G.contacts, i = e.1 ∨ i = e.2

/-- Strict order and equality agree on the two sides of the partial bijection. -/
def Increasing (P : Finset EndpointMatch) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P,
    (a.1 = b.1 ↔ a.2 = b.2) ∧ (a.1 < b.1 ↔ a.2 < b.2)

/-- The two endpoint pairs specified by a candidate contact correspondence. -/
def endpoints (c : ContactMatch) : Finset EndpointMatch :=
  {(c.1.1, c.2.1), (c.1.2, c.2.2)}

def Compatible (c d : ContactMatch) : Prop :=
  Increasing (endpoints c ∪ endpoints d)

noncomputable def score (G H : ContactMap) (P : Finset EndpointMatch) : ℕ := by
  classical
  exact (G.contacts.filter fun e => ∃ f ∈ H.contacts, endpoints (e, f) ⊆ P).card

def OverlapAtLeast (G H : ContactMap) (M : ℕ) : Prop :=
  ∃ P : Finset EndpointMatch,
    Increasing P ∧ (∀ p ∈ P, p.1 < G.numVertices ∧ p.2 < H.numVertices) ∧
      M ≤ score G H P

/-- Nat-only form of the signed interval `[i - 2*a, i + 2*b]`. -/
def PositionWindow (a b i p : ℕ) : Prop :=
  i ≤ p + 2 * a ∧ p ≤ i + 2 * b

def Candidate (G H : ContactMap) (M : ℕ) (c : ContactMatch) : Prop :=
  c.1 ∈ G.contacts ∧ c.2 ∈ H.contacts ∧
    PositionWindow (G.contacts.card - M) (H.contacts.card - M) c.1.1 c.2.1 ∧
    PositionWindow (G.contacts.card - M) (H.contacts.card - M) c.1.2 c.2.2

def PairwiseCompatible (X : Finset ContactMatch) : Prop :=
  ∀ c ∈ X, ∀ d ∈ X, c ≠ d → Compatible c d

abbrev Slot (r : ℕ) := Fin r × Bool

/-- Distinct slots conflict if they are for one contact or disagree as correspondences. -/
def Conflict {r : ℕ} (f : Slot r → ContactMatch) (u v : Slot r) : Prop :=
  u ≠ v ∧ (u.1 = v.1 ∨ ¬Compatible (f u) (f v))

def Retained {r : ℕ} (f : Slot r → ContactMatch) (X : Finset (Slot r)) : Prop :=
  ∀ u ∈ X, ∀ v ∈ X, u ≠ v → u.1 ≠ v.1 ∧ Compatible (f u) (f v)

def SlotCover {r : ℕ} (f : Slot r → ContactMatch) (X : Finset (Slot r)) : Prop :=
  ∀ u v, Conflict f u v → u ∈ X ∨ v ∈ X

def FractionalCover {r : ℕ} (f : Slot r → ContactMatch) (x : Slot r → ℚ) : Prop :=
  (∀ u, 0 ≤ x u) ∧ ∀ u v, Conflict f u v → 1 ≤ x u + x v

/-- The transpose-grid pairing between two ordered halves of length L squared. -/
def gridContacts (L : ℕ) : Finset Contact :=
  (Finset.univ : Finset (Fin L × Fin L)).image fun uv =>
    (uv.1.val * L + uv.2.val, L ^ 2 + uv.2.val * L + uv.1.val)

end ContactWindow
-- END SHARED DEFINITIONS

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
  sorry

/-- The window supports at most a product of the two coordinate widths. -/
theorem window_card_bound (G H : ContactMap) (M : ℕ) (e : Contact)
    (X : Finset ContactMatch) (h : ∀ c ∈ X, c.1 = e ∧ Candidate G H M c) :
    X.card ≤ (2 * ((G.contacts.card - M) + (H.contacts.card - M)) + 1) ^ 2 := by
  sorry

/-- Lemma 2, integral part. Complements turn retained slots into covers and conversely. -/
theorem retained_iff_cover {r : ℕ} (f : Slot r → ContactMatch) (h : ℕ) :
    (∃ X : Finset (Slot r), Retained f X ∧ r - h ≤ X.card) ↔
      ∃ Y : Finset (Slot r), SlotCover f Y ∧ Y.card ≤ r + h := by
  sorry

/-- Lemma 2, fractional part. The r disjoint slot edges give an attained LP optimum r. -/
theorem slot_lp_value {r : ℕ} (f : Slot r → ContactMatch) :
    (∃ x : Slot r → ℚ, FractionalCover f x ∧ (∑ u, x u) = (r : ℚ)) ∧
      ∀ x : Slot r → ℚ, FractionalCover f x → (r : ℚ) ≤ ∑ u, x u := by
  sorry

/-- The mixed crossing and nesting example is sparse in contact windows. -/
theorem grid_contacts_sparse_and_mixed (L k : ℕ) (hL : 2 * k + 2 ≤ L) :
    (∀ e ∈ gridContacts L, ∀ f ∈ gridContacts L, e ≠ f →
      e.1 + 2 * k < f.1 ∨ f.1 + 2 * k < e.1 ∨
        e.2 + 2 * k < f.2 ∨ f.2 + 2 * k < e.2) ∧
    (∃ e ∈ gridContacts L, ∃ f ∈ gridContacts L,
      e.1 < f.1 ∧ f.1 < e.2 ∧ e.2 < f.2) ∧
    (∃ e ∈ gridContacts L, ∃ f ∈ gridContacts L,
      e.1 < f.1 ∧ f.1 < f.2 ∧ f.2 < e.2) := by
  sorry

end ContactWindowChallenge
