import BestSplitCuts.Defs

namespace BestSplitCuts
open scoped BigOperators

theorem cutBit_nonneg (a b : Bool) : 0 ≤ cutBit a b := by
  cases a <;> cases b <;> norm_num [cutBit]

theorem cutBit_le_one (a b : Bool) : cutBit a b ≤ 1 := by
  cases a <;> cases b <;> norm_num [cutBit]

theorem length_bound (p : List Move) : p.length ≤ (consumed p).1 + (consumed p).2 := by
  induction p with
  | nil => simp [consumed]
  | cons d p ih => cases d <;> simp only [consumed, List.length_cons] <;> omega

/-- All literal profile alignments, with no gap-gap column, are enumerated. -/
theorem legal_words (p : List Move) :
    Legal p ↔ p = [.D] ∨ p = [.H, .V] ∨ p = [.V, .H] := by
  constructor
  · intro hp
    change consumed p = (1, 1) at hp
    have hl : p.length ≤ 2 := by simpa [hp] using length_bound p
    cases p with
    | nil => simp [consumed] at hp
    | cons a p =>
        cases p with
        | nil => cases a <;> simp_all [consumed]
        | cons b p =>
            cases p with
            | nil => cases a <;> cases b <;> simp_all [consumed]
            | cons c p => simp only [List.length_cons] at hl; omega
  · rintro (rfl | rfl | rfl) <;> rfl

variable {V E : Type*} [Fintype E]

theorem diagonal_cost (M : PairModel V E) (x : V → Bool) :
    literalCost M x [.D] = baseline M := by
  simp [literalCost, baseline, firstTime]

private theorem separated_pair (c g w : ℚ) (a b : Bool) :
    w * (if firstTime a [.H, .V] = firstTime b [.H, .V] then c else 2*g) =
      w*c - w*(c-2*g)*cutBit a b := by
  cases a <;> cases b <;> simp [firstTime, cutBit] <;> ring

theorem separated_cost (M : PairModel V E) (x : V → Bool) :
    literalCost M x [.H, .V] = baseline M - cutGain M x ∧
    literalCost M x [.V, .H] = baseline M - cutGain M x := by
  constructor
  · unfold literalCost baseline cutGain
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    exact separated_pair _ _ _ _ _
  · unfold literalCost baseline cutGain
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    cases h₁ : x (M.first e) <;> cases h₂ : x (M.second e) <;>
      simp [firstTime, cutBit] <;> ring

/-- This is an attained minimum over every literal profile alignment. -/
theorem splitCost_exact (M : PairModel V E) (x : V → Bool) :
    (∀ p, Legal p → splitCost M x ≤ literalCost M x p) ∧
    (∃ p, Legal p ∧ literalCost M x p = splitCost M x) := by
  constructor
  · intro p hp
    rcases (legal_words p).mp hp with rfl | rfl | rfl
    · rw [diagonal_cost]; exact min_le_left _ _
    · rw [(separated_cost M x).1]; exact min_le_right _ _
    · rw [(separated_cost M x).2]; exact min_le_right _ _
  · by_cases h : baseline M ≤ baseline M - cutGain M x
    · exact ⟨[.D], rfl, by rw [diagonal_cost, splitCost, min_eq_left h]⟩
    · exact ⟨[.H, .V], rfl, by
        rw [(separated_cost M x).1, splitCost, min_eq_right (le_of_not_ge h)]⟩

theorem splitCost_formula (M : PairModel V E) (x : V → Bool) :
    splitCost M x = baseline M - max 0 (cutGain M x) := by
  unfold splitCost
  by_cases h : 0 ≤ cutGain M x
  · rw [max_eq_right h, min_eq_right (by linarith)]
  · rw [max_eq_left (le_of_not_ge h), min_eq_left (by linarith)]
    ring

/-- Any positive improvement forces a proper bipartition. -/
theorem positive_gain_proper (M : PairModel V E) (x : V → Bool)
    (h : 0 < cutGain M x) : Proper x := by
  by_contra hp
  have heq : ∀ a b, x a = x b := by
    intro a b
    by_contra hn
    exact hp ⟨a, b, hn⟩
  have hz : cutGain M x = 0 := by
    unfold cutGain
    apply Finset.sum_eq_zero
    intro e _
    simp [cutBit, heq (M.first e) (M.second e)]
  linarith

/-- Positive one-step improvements are exactly positive weighted cuts, with a
proper split and a literal legal profile path in the alignment-side statement. -/
theorem positive_threshold (M : PairModel V E) (k : ℚ) (hk : 0 < k) :
    (∃ x : V → Bool, k ≤ cutGain M x) ↔
    (∃ x : V → Bool, Proper x ∧ ∃ p, Legal p ∧
      literalCost M x p ≤ baseline M - k) := by
  constructor
  · rintro ⟨x, hx⟩
    have hpos : 0 < cutGain M x := lt_of_lt_of_le hk hx
    obtain ⟨p, hp, heq⟩ := (splitCost_exact M x).2
    refine ⟨x, positive_gain_proper M x hpos, p, hp, ?_⟩
    rw [heq, splitCost_formula, max_eq_right hpos.le]
    linarith
  · rintro ⟨x, _, p, hp, hc⟩
    refine ⟨x, ?_⟩
    have hb := (splitCost_exact M x).1 p hp
    rw [splitCost_formula] at hb
    by_cases hg : 0 ≤ cutGain M x
    · rw [max_eq_right hg] at hb
      linarith
    · rw [max_eq_left (le_of_not_ge hg)] at hb
      linarith

/-- With a genuine metric through the gap, the initial column is already optimal. -/
theorem gap_triangle_no_improvement (M : PairModel V E) (x : V → Bool)
    (hw : ∀ e, 0 ≤ M.weight e)
    (htriangle : ∀ e, 0 < M.weight e → M.substitution e ≤ 2 * M.gap) :
    splitCost M x = baseline M := by
  have hg : cutGain M x ≤ 0 := by
    apply Finset.sum_nonpos
    intro e _
    by_cases hz : M.weight e = 0
    · simp [hz]
    have hp : 0 < M.weight e := lt_of_le_of_ne (hw e) (Ne.symm hz)
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (hw e) (sub_nonpos.mpr (htriangle e hp)))
      (cutBit_nonneg _ _)
  rw [splitCost_formula, max_eq_left hg, sub_zero]

/-- For two residue types, fixed mismatch3/gap1 scoring has an exact optimum:
separate the letters. Arbitrary nonnegative pair weights are allowed. -/
theorem binary_gain_optimal (u v : E → V) (w : E → ℚ) (label x : V → Bool)
    (hw : ∀ e, 0 ≤ w e) :
    cutGain (labelledModel u v w label) x ≤
      cutGain (labelledModel u v w label) label := by
  unfold cutGain
  apply Finset.sum_le_sum
  intro e _
  have h := hw e
  cases h₁ : label (u e) <;> cases h₂ : label (v e) <;>
    cases h₃ : x (u e) <;> cases h₄ : x (v e) <;>
    simp [labelledModel, uniformCost, cutBit, h₁, h₂, h₃, h₄] <;> linarith

theorem binary_split_optimal (u v : E → V) (w : E → ℚ) (label x : V → Bool)
    (hw : ∀ e, 0 ≤ w e) :
    splitCost (labelledModel u v w label) label ≤
      splitCost (labelledModel u v w label) x := by
  rw [splitCost_formula, splitCost_formula]
  exact sub_le_sub_left (max_le_max_left 0 (binary_gain_optimal u v w label x hw)) _

/-- A legal proper split attains the binary optimum even for monochromatic
input: in that case any proper split realigns diagonally at the original cost. -/
theorem binary_proper_optimum [Nontrivial V]
    (u v : E → V) (w : E → ℚ) (label : V → Bool) (hw : ∀ e, 0 ≤ w e) :
    ∃ x : V → Bool, Proper x ∧
      ∀ y : V → Bool, splitCost (labelledModel u v w label) x ≤
        splitCost (labelledModel u v w label) y := by
  classical
  by_cases hp : Proper label
  · exact ⟨label, hp, fun y => binary_split_optimal u v w label y hw⟩
  · have heq : ∀ a b, label a = label b := by
      intro a b
      by_contra hn
      exact hp ⟨a, b, hn⟩
    have htriangle : ∀ e, (labelledModel u v w label).substitution e ≤
        2 * (labelledModel u v w label).gap := by
      intro e
      norm_num [labelledModel, uniformCost, heq (u e) (v e)]
    have hall : ∀ y, splitCost (labelledModel u v w label) y =
        baseline (labelledModel u v w label) := fun y =>
      gap_triangle_no_improvement _ y hw (fun e _ => htriangle e)
    obtain ⟨a, b, hab⟩ := exists_pair_ne V
    let x : V → Bool := fun z => decide (z = a)
    refine ⟨x, ⟨a, b, ?_⟩, ?_⟩
    · simp [x, Ne.symm hab]
    · intro y
      rw [hall, hall]

end BestSplitCuts
