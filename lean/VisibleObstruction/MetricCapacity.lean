module
public import VisibleObstruction.Defs

@[expose] public section

/-!
Source-reviewed, uncompiled draft.  This file is deliberately independent of
network graph lemmas.  A binary network with k reticulations supplies a map F
from its k switching bits to clade families; no validity/cardinality assumption
on those clade families is needed for the lower bound.

The literal graph decoder `display` from Defs instantiates F in Main.
-/

open scoped symmDiff

namespace VisibleObstruction

/-- The RF triangle inequality, oriented through a common center B. -/
theorem rf_triangle {l : ℕ} (A B C : Clades l) :
    rf A C ≤ rf A B + rf C B := by
  have hsub : A ∆ C ⊆ (A ∆ B) ∪ (C ∆ B) := by
    intro x hx
    simp only [Finset.mem_symmDiff, Finset.mem_union] at hx ⊢
    tauto
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- The total RF error for any chosen switchings, not necessarily nearest ones. -/
def chosenError {l k : ℕ} (F : (Fin k → Bool) → Clades l)
    (Q : Fin 3 → Clades l) (s : Fin 3 → (Fin k → Bool)) : ℕ :=
  rf (Q 0) (F (s 0)) + rf (Q 1) (F (s 1)) + rf (Q 2) (F (s 2))

/-- Three functions on a singleton Boolean coordinate cannot all be distinct. -/
theorem one_bit_collision (s : Fin 3 → (Fin 1 → Bool)) :
    s 0 = s 1 ∨ s 0 = s 2 ∨ s 1 = s 2 := by
  classical
  by_cases h01 : s 0 = s 1
  · exact Or.inl h01
  by_cases h02 : s 0 = s 2
  · exact Or.inr (Or.inl h02)
  by_cases h12 : s 1 = s 2
  · exact Or.inr (Or.inr h12)
  have hthree : ({s 0, s 1, s 2} : Finset (Fin 1 → Bool)).card = 3 := by
    simp [h01, h02, h12]
  have hle := Finset.card_le_card
    (Finset.subset_univ ({s 0, s 1, s 2} : Finset (Fin 1 → Bool)))
  have huniv : (Finset.univ : Finset (Fin 1 → Bool)).card = 2 := by
    simp [Fintype.card_fun]
  omega

/-- With no switching bits, one center must serve both endpoint trees. -/
theorem zero_bit_error_lower {l : ℕ} (F : (Fin 0 → Bool) → Clades l)
    (Q : Fin 3 → Clades l) (s : Fin 3 → (Fin 0 → Bool))
    (h02 : rf (Q 0) (Q 2) = 4) :
    4 ≤ chosenError F Q s := by
  have hs : s 0 = s 2 := by
    funext i
    exact Fin.elim0 i
  have htri : rf (Q 0) (Q 2) ≤
      rf (Q 0) (F (s 0)) + rf (Q 2) (F (s 2)) := by
    calc
      rf (Q 0) (Q 2) ≤ rf (Q 0) (F (s 0)) + rf (Q 2) (F (s 0)) :=
        rf_triangle _ _ _
      _ = rf (Q 0) (F (s 0)) + rf (Q 2) (F (s 2)) := by rw [hs]
  dsimp [chosenError]
  omega

/-- With one switching bit, two of the three chosen centers coincide. -/
theorem one_bit_error_lower {l : ℕ} (F : (Fin 1 → Bool) → Clades l)
    (Q : Fin 3 → Clades l) (s : Fin 3 → (Fin 1 → Bool))
    (h01 : 2 ≤ rf (Q 0) (Q 1))
    (h02 : 2 ≤ rf (Q 0) (Q 2))
    (h12 : 2 ≤ rf (Q 1) (Q 2)) :
    2 ≤ chosenError F Q s := by
  rcases one_bit_collision s with hs | hs | hs
  · have htri : rf (Q 0) (Q 1) ≤
        rf (Q 0) (F (s 0)) + rf (Q 1) (F (s 1)) := by
      calc
        rf (Q 0) (Q 1) ≤ rf (Q 0) (F (s 0)) + rf (Q 1) (F (s 0)) :=
          rf_triangle _ _ _
        _ = rf (Q 0) (F (s 0)) + rf (Q 1) (F (s 1)) := by rw [hs]
    dsimp [chosenError]
    omega
  · have htri : rf (Q 0) (Q 2) ≤
        rf (Q 0) (F (s 0)) + rf (Q 2) (F (s 2)) := by
      calc
        rf (Q 0) (Q 2) ≤ rf (Q 0) (F (s 0)) + rf (Q 2) (F (s 0)) :=
          rf_triangle _ _ _
        _ = rf (Q 0) (F (s 0)) + rf (Q 2) (F (s 2)) := by rw [hs]
    dsimp [chosenError]
    omega
  · have htri : rf (Q 1) (Q 2) ≤
        rf (Q 1) (F (s 1)) + rf (Q 2) (F (s 2)) := by
      calc
        rf (Q 1) (Q 2) ≤ rf (Q 1) (F (s 1)) + rf (Q 2) (F (s 1)) :=
          rf_triangle _ _ _
        _ = rf (Q 1) (F (s 1)) + rf (Q 2) (F (s 2)) := by rw [hs]
    dsimp [chosenError]
    omega

/-- The exact lower envelope used by the witness; all nonnegative integer
weights are allowed.  The network-free statement is stronger than needed. -/
theorem weighted_lower {l k : ℕ} (F : (Fin k → Bool) → Clades l)
    (Q : Fin 3 → Clades l) (s : Fin 3 → (Fin k → Bool))
    (we wr : ℕ) (h02 : rf (Q 0) (Q 2) = 4)
    (h01 : 2 ≤ rf (Q 0) (Q 1)) (h12 : 2 ≤ rf (Q 1) (Q 2)) :
    min (4 * we) (2 * wr) ≤ we * chosenError F Q s + wr * k := by
  by_cases hk0 : k = 0
  · subst k
    have herr := zero_bit_error_lower F Q s h02
    have hmul := Nat.mul_le_mul_left we herr
    have hm := min_le_left (4 * we) (2 * wr)
    nlinarith
  by_cases hk1 : k = 1
  · subst k
    have h02' : 2 ≤ rf (Q 0) (Q 2) := by omega
    have herr := one_bit_error_lower F Q s h01 h02' h12
    have hmul := Nat.mul_le_mul_left we herr
    by_cases hw : wr ≤ 2 * we
    · have hm := min_le_right (4 * we) (2 * wr)
      nlinarith
    · have hm := min_le_left (4 * we) (2 * wr)
      nlinarith
  · have hk : 2 ≤ k := by omega
    have hmul := Nat.mul_le_mul_left wr hk
    have hm := min_le_right (4 * we) (2 * wr)
    nlinarith

end VisibleObstruction
