module

public import CoupledQuartets.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

namespace CoupledQuartets


variable {v : ℕ}

lemma at_latest (s : QuartetState v) : ∃ i, s i = latest s := by
  unfold latest
  rcases max_choice (max (s 0) (s 1)) (max (s 2) (s 3)) with e|e <;> rw [e]
  · rcases max_choice (s 0) (s 1) with e|e
    · exact ⟨0,e.symm⟩
    · exact ⟨1,e.symm⟩
  · rcases max_choice (s 2) (s 3) with e|e
    · exact ⟨2,e.symm⟩
    · exact ⟨3,e.symm⟩

lemma le_latest (s : QuartetState v) (i : Label) : s i ≤ latest s := by
  unfold latest
  fin_cases i
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

lemma latest_decreases (N : Network v) (s : QuartetState v)
    (a : Label → Slot) (h : (latest s).val ≠ 0) :
    latest (advance N s a) < latest s := by
  obtain ⟨i,hi⟩ := at_latest (advance N s a)
  rw [← hi,advance]
  split
  · exact N.parent_lt _ h _
  · exact lt_of_le_of_ne (le_latest s i) (by assumption)

theorem advance_decreases {v : ℕ} (N : Network v) (s : QuartetState v)
    (a : Label → Slot) (h : (latest s).val ≠ 0) :
    (∑ i : Label, (advance N s a i).val) < ∑ i : Label, (s i).val := by
  apply Finset.sum_lt_sum
  · intro i _
    unfold advance
    split
    · rename_i e
      exact Fin.le_def.mp ((N.parent_lt _ h _).le.trans_eq e.symm)
    · exact le_rfl
  · obtain ⟨i,hi⟩ := at_latest s
    refine ⟨i,Finset.mem_univ _,?_⟩
    exact Fin.lt_def.mp (((le_latest _ i).trans_lt (latest_decreases N s a h)).trans_eq hi.symm)

theorem shared_state_count (v : ℕ) : Fintype.card (QuartetState v) = v^4 := by
  simp [QuartetState,Label]

theorem fuel_stable (N : Network v) (common : Bool) (s : QuartetState v) (i : Resolution)
    (k l : ℕ) (hk : (latest s).val ≤ k) (hl : (latest s).val ≤ l) :
    value N common k s i = value N common l s i := by
  induction k generalizing s l with
  | zero =>
    have hz : (latest s).val = 0 := Nat.eq_zero_of_le_zero hk
    cases l <;> simp [value,hz]
  | succ k ih =>
    by_cases h : (latest s).val = 0
    · cases l <;> simp [value,h]
    cases l with
    | zero => exact (h (Nat.eq_zero_of_le_zero hl)).elim
    | succ l =>
      simp only [value,ite_eq_right h]
      apply Finset.sum_congr rfl
      intro a _
      have lt := Fin.lt_def.mp (latest_decreases N s a h)
      rw [ih (advance N s a) l (by omega) (by omega)]

theorem cf_recursion (N : Network v) (common : Bool) (s : QuartetState v) (i : Resolution) :
    cf N common s i =
      if (latest s).val = 0 then 1/3 else
      ∑ a : Label → Slot, allocationMass N common s a *
        (hit N s a 0 i + keep N s a 0 * hit N s a 1 i +
          keep N s a 0 * keep N s a 1 * cf N common (advance N s a) i) := by
  have h := (latest s).isLt
  unfold cf
  rw [fuel_stable N common s i (4*v) (4*v+1) (by omega) (by omega),value]


end CoupledQuartets
