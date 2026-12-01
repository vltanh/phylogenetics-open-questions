module

public import EntryRepair.Defs

@[expose] public section

set_option autoImplicit false

namespace EntryRepair

variable {R C A P : Type} [DecidableEq A]

omit [DecidableEq A] in
theorem repair_sameSupport (M : Matrix R C A) (side : R → P) (hap : P → C → A) :
    SameSupport M (repair M side hap) := by
  intro r c
  cases h : M r c <;> simp [repair, h]

omit [DecidableEq A] in
theorem repair_fits (M : Matrix R C A) (side : R → P) (hap : P → C → A) :
    Fits (repair M side hap) side hap := by
  intro r c a h
  cases hm : M r c <;> simp_all [repair]

theorem cost_mono_changes (cells : List (R × C)) (weight : R → C → Nat)
    (M N K : Matrix R C A)
    (h : ∀ r c, M r c ≠ N r c → M r c ≠ K r c) :
    cost cells weight M N ≤ cost cells weight M K := by
  induction cells with
  | nil => simp [cost]
  | cons cell rest ih =>
    rcases cell with ⟨r,c⟩
    simp only [cost]
    by_cases hn : M r c = N r c
    · simp only [hn, ↓reduceIte]
      split <;> omega
    · have hk := h r c hn
      simp only [hn, hk, ↓reduceIte]
      omega

theorem repair_cost_le_erasure (cells : List (R × C)) (weight : R → C → Nat)
    (M : Matrix R C A) (mask : R → C → Bool) (side : R → P) (hap : P → C → A)
    (fits : Fits (erase M mask) side hap) :
    cost cells weight M (repair M side hap) ≤ cost cells weight M (erase M mask) := by
  apply cost_mono_changes
  intro r c changed unchanged
  apply changed
  cases hm : M r c with
  | none => simp [repair, hm]
  | some a =>
    have hf := fits r c a (unchanged.symm.trans hm)
    simp [repair, hm, hf]

theorem erase_changes_fits (M N : Matrix R C A) (side : R → P) (hap : P → C → A)
    (fits : Fits N side hap) : Fits (erase M (changeMask M N)) side hap := by
  intro r c a h
  by_cases heq : M r c = N r c
  · apply fits r c a
    simpa [erase, changeMask, heq] using h
  · simp [erase, changeMask, heq] at h

theorem erase_changes_cost_eq (cells : List (R × C)) (weight : R → C → Nat)
    (M N : Matrix R C A) (support : SameSupport M N) :
    cost cells weight M (erase M (changeMask M N)) = cost cells weight M N := by
  induction cells with
  | nil => rfl
  | cons cell rest ih =>
    rcases cell with ⟨r,c⟩
    simp only [cost, ih]
    by_cases heq : M r c = N r c
    · simp [erase, changeMask, heq]
    · have hm : M r c ≠ none := by
        intro hnone
        exact heq (hnone.trans ((support r c).mp hnone).symm)
      simp [erase, changeMask, heq, hm]

/-- For every budget, alphabet, number of haplotypes, gap pattern, and
nonnegative integral cell weighting, erasing and correcting are equivalent. -/
theorem weighted_budget_equivalence (cells : List (R × C)) (weight : R → C → Nat)
    (M : Matrix R C A) (P : Type) (budget : Nat) :
    RemovalBudget cells weight M P budget ↔ CorrectionBudget cells weight M P budget := by
  constructor
  · rintro ⟨mask, side, hap, fits, bound⟩
    exact ⟨repair M side hap, side, hap, repair_sameSupport M side hap,
      repair_fits M side hap, Nat.le_trans
        (repair_cost_le_erasure cells weight M mask side hap fits) bound⟩
  · rintro ⟨N, side, hap, support, fits, bound⟩
    refine ⟨changeMask M N, side, hap, erase_changes_fits M N side hap fits, ?_⟩
    rw [erase_changes_cost_eq cells weight M N support]
    exact bound

end EntryRepair
