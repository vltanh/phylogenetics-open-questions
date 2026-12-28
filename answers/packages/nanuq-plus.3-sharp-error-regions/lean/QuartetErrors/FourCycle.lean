module

public import QuartetErrors.Margins

@[expose] public section

namespace QuartetErrors

/-- Paper Theorem 7: an explicit strictly stochastic inverse for the 4-cycle law. -/
theorem four_cycle_inverse {q : Vec} (hq : Prob q)
    (hmin : 0 < q 2) (h20 : q 2 < q 0) (h21 : q 2 < q 1) :
    let g := (1 + q 1 - q 0) / 2
    let a := 3 * q 2 / (1 + q 0 - q 1)
    let b := 3 * q 2 / (1 + q 1 - q 0)
    0 < g ∧ g < 1 ∧ 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧
      fourCycle g a b = q := by
  let g := (1 + q 1 - q 0) / 2
  let a := 3 * q 2 / (1 + q 0 - q 1)
  let b := 3 * q 2 / (1 + q 1 - q 0)
  change 0 < g ∧ g < 1 ∧ 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧
    fourCycle g a b = q
  have hs := hq.2
  unfold total at hs
  have hda : 0 < 1 + q 0 - q 1 := by linarith
  have hdb : 0 < 1 + q 1 - q 0 := by linarith
  have hg0 : 0 < g := by dsimp [g]; linarith
  have hg1 : g < 1 := by dsimp [g]; linarith
  have ha0 : 0 < a := div_pos (by linarith) hda
  have hb0 : 0 < b := div_pos (by linarith) hdb
  have ha1 : a < 1 := by
    dsimp [a]
    apply (div_lt_iff₀ hda).mpr
    linarith
  have hb1 : b < 1 := by
    dsimp [b]
    apply (div_lt_iff₀ hdb).mpr
    linarith
  have hga : (1 - g) * a = 3 * q 2 / 2 := by
    dsimp [g, a]
    field_simp [ne_of_gt hda]
    ring
  have hgb : g * b = 3 * q 2 / 2 := by
    dsimp [g, b]
    field_simp [ne_of_gt hdb]
  have hgdef : 2 * g = 1 + q 1 - q 0 := by dsimp [g]; ring
  refine ⟨hg0, hg1, ha0, ha1, hb0, hb1, ?_⟩
  funext j
  fin_cases j <;> simp [fourCycle] <;> nlinarith

/-- Paper Corollary 8: sharp observational ambiguity between a tree and a 4-cycle. -/
theorem tree_cycle_ambiguity {q : Vec} (hq : Prob q)
    (h01 : q 1 < q 0) (h12 : q 2 < q 1) (hmin : 0 < q 2) :
    (∃ t, 0 < t ∧ t < 1 / 3 ∧ Reachable (q 1 - q 2) (spoke t) q) ∧
    (∃ g a b, 0 < g ∧ g < 1 ∧ 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧
      fourCycle g a b = q) ∧
    (∀ e : ℝ, 0 ≤ e → e ≤ 1 → e < q 1 - q 2 → ¬ AnyTreeFeasible e q) := by
  constructor
  · have h := positive_tree_attainer hq (le_of_lt h01) (le_of_lt h12)
      hmin (lt_trans h12 h01)
    exact ⟨q 2 / (1 - (q 1 - q 2)), h⟩
  · constructor
    · refine ⟨(1 + q 1 - q 0) / 2, 3 * q 2 / (1 + q 0 - q 1),
        3 * q 2 / (1 + q 1 - q 0), ?_⟩
      exact four_cycle_inverse hq hmin (lt_trans h12 h01) h12
    · intro e he he1 hsmall hfeas
      have hbudget := (any_tree_feasible_iff he he1 hq).mp hfeas
      rw [tree_margin_sorted hq (le_of_lt h01) (le_of_lt h12)] at hbudget
      linarith

end QuartetErrors
