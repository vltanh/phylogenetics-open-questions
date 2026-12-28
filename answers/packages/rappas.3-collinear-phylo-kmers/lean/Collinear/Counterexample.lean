import Mathlib

/-! An arbitrary-k information-loss example using strictly positive, normalized
DNA profiles. -/

-- BEGIN COUNTEREXAMPLE DEFINITIONS
open scoped NNReal

namespace Collinear
noncomputable section

abbrev DNA := Fin 4

/-- The preferred base has probability 1/2; each other base has probability 1/6. -/
def emit (c a : DNA) : ℝ≥0 := if c = a then 1 / 2 else 1 / 6

/-- Restricted to positions 0,...,2k-1, this is A^k C A^(k-1). -/
def centerS (k i : ℕ) : DNA := if i = k then 1 else 0

/-- Restricted to positions 0,...,2k-1, this is A^(k-1) C A^k. -/
def centerT (k i : ℕ) : DNA := if i + 1 = k then 1 else 0

def windowScore (center : ℕ → DNA) (k j : ℕ) (word : Fin k → DNA) : ℝ≥0 :=
  ∏ t : Fin k, emit (center (j + t.val)) (word t)

/-- There are exactly k+1 length-k windows in a length-2k profile. -/
def dbScore (center : ℕ → DNA) (k : ℕ) (word : Fin k → DNA) : ℝ≥0 :=
  (Finset.range (k + 1)).sup fun j => windowScore center k j word

def dbVector (center : ℕ → DNA) (k : ℕ) : (Fin k → DNA) → ℝ≥0 :=
  fun word => dbScore center k word

/-- Full ordered matching of preferred symbols, without reusing either position. -/
def FullCollinear (query reference : ℕ → DNA) (n : ℕ) : Prop :=
  ∃ f : Fin n → Fin n, StrictMono f ∧
    ∀ i : Fin n, query i.val = reference (f i).val

end
end Collinear
-- END COUNTEREXAMPLE DEFINITIONS

namespace Collinear
noncomputable section

theorem emit_pos (c a : DNA) : 0 < emit c a := by
  unfold emit
  split_ifs <;> norm_num

theorem emit_sum (c : DNA) : (∑ a : DNA, emit c a) = 1 := by
  fin_cases c <;> norm_num [emit, Fin.sum_univ_succ]

theorem window_in_bounds (k j : ℕ) (hj : j ≤ k) (t : Fin k) :
    j + t.val < 2 * k := by
  have := t.isLt
  omega

theorem shifted_window (k j : ℕ) (word : Fin k → DNA) :
    windowScore (centerS k) k (j + 1) word =
      windowScore (centerT k) k j word := by
  unfold windowScore
  apply Finset.prod_congr rfl
  intro t _
  have h : j + 1 + t.val = j + t.val + 1 := by omega
  simp only [centerS, centerT, h]

theorem boundary_window (k : ℕ) (word : Fin k → DNA) :
    windowScore (centerS k) k 0 word =
      windowScore (centerT k) k k word := by
  unfold windowScore
  apply Finset.prod_congr rfl
  intro t _
  have hleft : 0 + t.val ≠ k := by have := t.isLt; omega
  have hright : k + t.val + 1 ≠ k := by omega
  simp only [centerS, centerT, hleft, hright, if_false]

/-- The complete max-over-position database agrees, for every possible DNA word. -/
theorem same_database (k : ℕ) (word : Fin k → DNA) :
    dbScore (centerS k) k word = dbScore (centerT k) k word := by
  unfold dbScore
  apply le_antisymm
  · apply Finset.sup_le
    intro j hj
    have hjlt : j < k + 1 := Finset.mem_range.mp hj
    by_cases hj0 : j = 0
    · subst j
      rw [boundary_window]
      exact Finset.le_sup (f := fun r => windowScore (centerT k) k r word)
        (Finset.mem_range.mpr (by omega : k < k + 1))
    · have hpred : j - 1 + 1 = j := by omega
      have hshift := shifted_window k (j - 1) word
      rw [hpred] at hshift
      rw [hshift]
      exact Finset.le_sup (f := fun r => windowScore (centerT k) k r word)
        (Finset.mem_range.mpr (by omega : j - 1 < k + 1))
  · apply Finset.sup_le
    intro j hj
    have hjlt : j < k + 1 := Finset.mem_range.mp hj
    by_cases hjk : j = k
    · subst j
      rw [← boundary_window]
      exact Finset.le_sup (f := fun r => windowScore (centerS k) k r word)
        (Finset.mem_range.mpr (by omega : 0 < k + 1))
    · rw [← shifted_window k j word]
      exact Finset.le_sup (f := fun r => windowScore (centerS k) k r word)
        (Finset.mem_range.mpr (by omega : j + 1 < k + 1))

theorem same_database_vector (k : ℕ) :
    dbVector (centerS k) k = dbVector (centerT k) k := by
  funext word
  exact same_database k word

theorem full_collinear_self (center : ℕ → DNA) (n : ℕ) :
    FullCollinear center center n := by
  exact ⟨id, strictMono_id, fun _ => rfl⟩

theorem no_full_collinear_shift (k : ℕ) (hk : 0 < k) :
    ¬ FullCollinear (centerS k) (centerT k) (2 * k) := by
  rintro ⟨f, hf, hmatch⟩
  let i : Fin (2 * k) := ⟨k - 1, by omega⟩
  have h := hmatch i
  rw [hf.apply_eq] at h
  have hleft : k - 1 ≠ k := by omega
  have hright : k - 1 + 1 = k := by omega
  norm_num [i, centerS, centerT, hleft, hright] at h

/-- No summary-based procedure can decide even this full-collinearity predicate. -/
theorem no_database_decoder (k : ℕ) (hk : 0 < k) :
    ¬ ∃ decoder : ((Fin k → DNA) → ℝ≥0) → Prop,
      ∀ center : ℕ → DNA,
        decoder (dbVector center k) ↔ FullCollinear (centerS k) center (2 * k) := by
  rintro ⟨decoder, hdecoder⟩
  have hs : decoder (dbVector (centerS k) k) :=
    (hdecoder (centerS k)).mpr (full_collinear_self (centerS k) (2 * k))
  have ht : decoder (dbVector (centerT k) k) := by
    rw [← same_database_vector k]
    exact hs
  exact no_full_collinear_shift k hk ((hdecoder (centerT k)).mp ht)

end
end Collinear
