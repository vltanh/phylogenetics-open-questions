import NJAverages.Defs

open scoped BigOperators
open Finset NJAverages

namespace NJAveragesChallenge

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {L : Type*} [Fintype L]

theorem pendant_shift_q (d : V → V → ℝ) (s : V → ℝ) (i j : V)
    (hij : i ≠ j) :
    qScore (shift d s) i j = qScore d i j - 2 * ∑ x : V, s x := by
  sorry

theorem shared_q_comparison (d : V → V → ℝ) (hd : isDissimilarity d)
    (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    qScore d a c - qScore d a b = sharedMargin d a b c := by
  sorry

theorem disjoint_q_comparison (d : V → V → ℝ) (hd : isDissimilarity d)
    (a b i j : V) (hab : a ≠ b) (hai : a ≠ i) (haj : a ≠ j)
    (hbi : b ≠ i) (hbj : b ≠ j) (hij : i ≠ j) :
    qScore d i j - qScore d a b = disjointMargin d a b i j := by
  sorry

theorem averaged_row_budget (e : L → L → ℝ) (w : V → L → ℝ) (B : ℝ)
    (hrow : rowBudget e B) (hw : ∀ A a, 0 ≤ w A a)
    (hnorm : ∀ A, ∑ a : L, w A a = 1) (hpartition : ∀ a, ∑ A : V, w A a ≤ 1) :
    rowBudget (averaged e w) B := by
  sorry

omit [Fintype V] in
theorem averaged_half_weight (e : L → L → ℝ) (w : V → L → ℝ) (B : ℝ)
    (hrow : rowBudget e B) (hw : ∀ A a, 0 ≤ w A a)
    (hnorm : ∀ A, ∑ a : L, w A a = 1)
    (A C : V) (hhalf : ∀ a, w C a ≤ 1 / 2) :
    |averaged e w A C| ≤ B / 2 := by
  sorry

omit [Fintype V] in
theorem one_outlier_averaged [DecidableEq L] (e : L → L → ℝ) (w : V → L → ℝ)
    (u v : L) (H : ℝ) (huv : u ≠ v) (he : supportAt e u v H)
    (A C : V) (hAC : A ≠ C) :
    averaged e w A C = H * (w A u * w C v + w A v * w C u) := by
  sorry

theorem positive_shared_margin (e : V → V → ℝ) (B : ℝ)
    (hnonneg : ∀ i j, 0 ≤ e i j)
    (hrow : rowBudget e B) (a b c : V)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hcherry : e a b ≤ B / 2) :
    -sharedMargin e a b c ≤ ((Fintype.card V : ℝ) - 3) * (B / 2) + B := by
  sorry

theorem positive_disjoint_margin (e : V → V → ℝ) (B : ℝ)
    (hnonneg : ∀ i j, 0 ≤ e i j)
    (hrow : rowBudget e B) (a b i j : V)
    (hab : a ≠ b) (hai : a ≠ i) (haj : a ≠ j)
    (hbi : b ≠ i) (hbj : b ≠ j) (hij : i ≠ j) (hcherry : e a b ≤ B / 2) :
    -disjointMargin e a b i j ≤ (Fintype.card V : ℝ) * B / 2 := by
  sorry

/-- One NJ step with the shared and disjoint tree-metric witnesses of Section 3. -/
theorem positive_row_budget_step (d e : V → V → ℝ) (cherry : V → V → Prop)
    (B μ : ℝ) (hμ : 0 < μ) (hB : B < 2 * μ) (hm : 5 ≤ Fintype.card V)
    (hd : isDissimilarity d) (he : isDissimilarity e)
    (hnonneg : ∀ i j, 0 ≤ e i j) (hrow : rowBudget e B)
    (hcherry : ∀ a b, cherry a b → e a b ≤ B / 2)
    (hwitness : ∀ i j, i ≠ j → (¬ cherry i j) →
      (∃ a, a ≠ i ∧ a ≠ j ∧
        ((cherry i a ∧ 2 * ((Fintype.card V : ℝ) - 3) * μ ≤ sharedMargin d i a j) ∨
         (cherry j a ∧ 2 * ((Fintype.card V : ℝ) - 3) * μ ≤ sharedMargin d j a i))) ∨
      (6 ≤ Fintype.card V ∧ ∃ a b, cherry a b ∧ a ≠ b ∧
        a ≠ i ∧ a ≠ j ∧ b ≠ i ∧ b ≠ j ∧
        (3 * (Fintype.card V : ℝ) - 10) * μ ≤ disjointMargin d a b i j))
    (i j : V) (hij : i ≠ j) (hmin : ∀ a b, a ≠ b →
      qScore (fun a b => d a b + e a b) i j ≤ qScore (fun a b => d a b + e a b) a b) :
    cherry i j := by
  sorry

end NJAveragesChallenge
