module

public import QuartetReplication.Defs

@[expose] public section

open scoped BigOperators
open Finset

namespace QuartetReplication

theorem kingmanMGF_closed (n : ℕ) : kingmanMGF n = 3 * ((n : ℝ) + 1) / ((n : ℝ) + 3) := by
  induction n with
  | zero => norm_num [kingmanMGF]
  | succ n ih =>
    rw [kingmanMGF, ih]
    push_cast
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h3 : (n : ℝ) + 3 ≠ 0 := by positivity
    have h4 : (n : ℝ) + 4 ≠ 0 := by positivity
    field_simp
    ring

theorem kingmanMGF_lt_three (n : ℕ) : kingmanMGF n < 3 := by
  rw [kingmanMGF_closed]
  apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 3)).2
  linarith

theorem kingmanMGF_nonneg (n : ℕ) : 0 ≤ kingmanMGF n := by
  rw [kingmanMGF_closed]
  positivity

/-- The conditional survival probability after the final exponential waiting time. -/
theorem conditional_survival_bound (s T : ℝ) :
    min 1 (Real.exp (s - T)) ≤ Real.exp (-T) * Real.exp s := by
  calc
    min 1 (Real.exp (s - T)) ≤ Real.exp (s - T) := min_le_right _ _
    _ = Real.exp (-T) * Real.exp s := by rw [← Real.exp_add]; congr 1; ring

/-- This arithmetic lemma applies after integrating the preceding conditional bound. -/
theorem finite_stem_tail (n : ℕ) (T b : ℝ)
    (hb : b ≤ Real.exp (-T) * kingmanMGF n) : b ≤ 3 * Real.exp (-T) := by
  have h := mul_le_mul_of_nonneg_left (le_of_lt (kingmanMGF_lt_three n))
    (le_of_lt (Real.exp_pos (-T)))
  nlinarith

theorem four_stems (b : Fin 4 → ℝ) (T r : ℝ)
    (hb : ∀ i, b i ≤ 3 * Real.exp (-T)) (hr : 1 - ∑ i, b i ≤ r) :
    1 - 12 * Real.exp (-T) ≤ r := by
  have hsum : (∑ i, b i) ≤ 12 * Real.exp (-T) := by
    calc
      (∑ i, b i) ≤ ∑ _ : Fin 4, 3 * Real.exp (-T) := sum_le_sum fun i _ => hb i
      _ = _ := by simp; ring
  linarith

theorem explicit_stem_length (ε : ℝ) (hε : 0 < ε) :
    12 * Real.exp (-Real.log (12 / ε)) = ε := by
  have hratio : (0 : ℝ) < 12 / ε := div_pos (by norm_num) hε
  rw [Real.exp_neg, Real.exp_log hratio]
  field_simp

theorem quartet_card (m : ℕ) (j : Fin m) : (quartet m j).card = 4 := by
  simp [quartet]

theorem quartet_disjoint (m : ℕ) (j k : Fin m) (hjk : j ≠ k) :
    Disjoint (quartet m j) (quartet m k) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  have haj : a.2 = j := by simpa using (Finset.mem_product.mp ha).2
  have hak : a.2 = k := by simpa using (Finset.mem_product.mp hb).2
  exact hjk (haj.symm.trans hak)

theorem prune_graft {α β : Type*} (t : BTree α) (g : α → BTree β)
    (keep : β → Bool) (select : α → β)
    (hg : ∀ a, (g a).prune keep = some (.leaf (select a))) :
    (t.graft g).prune keep = some (t.map select) := by
  induction t with
  | leaf a => exact hg a
  | branch l r hl hr => simp [BTree.graft, BTree.prune, BTree.map, hl, hr, joinTrees]

end QuartetReplication
