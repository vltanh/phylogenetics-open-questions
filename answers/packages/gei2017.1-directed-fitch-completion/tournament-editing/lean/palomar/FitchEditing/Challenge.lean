import FitchEditing.Defs

/-! Independent challenge module; source-reviewed, not compiled. -/

namespace FitchEditingChallenge

open FitchEditing

theorem editCost_eq_literal {s : Shape} (T : Rel s.Leaf) (w : Weight s.Leaf)
    (c : Cotree s) (hT : Tournament T) (hw : SymmetricWeight w) :
    editCost T w c = literalCost T w c := by
  sorry

theorem round_ordered {s : Shape} (T : Rel s.Leaf) (w : Weight s.Leaf)
    (c : Cotree s) : (round T w c).Ordered := by
  sorry

theorem ordered_tournament {s : Shape} (c : Cotree s) (hc : c.Ordered) :
    Tournament c.arc := by
  sorry

theorem ordered_transitive {s : Shape} (c : Cotree s) (hc : c.Ordered) :
    ∀ x y z, c.arc x y = true → c.arc y z = true → c.arc x z = true := by
  sorry

theorem round_literal_le {s : Shape} (T : Rel s.Leaf) (w : Weight s.Leaf)
    (c : Cotree s) (hT : Tournament T) (hw : SymmetricWeight w) :
    literalCost T w (round T w c) ≤ literalCost T w c := by
  sorry

theorem ordered_cost_twice {s : Shape} (T : Rel s.Leaf) (w : Weight s.Leaf)
    (c : Cotree s) (hT : Tournament T) (hw : SymmetricWeight w)
    (hc : c.Ordered) : literalCost T w c = 2 * backwardCost T w c := by
  sorry

theorem all_budget_equivalence {V : Type*} (C : CotreeClass) (hC : ContainsOrders C)
    (T : Rel V) (w : Weight V) (hT : Tournament T) (hw : SymmetricWeight w)
    (budget : ℕ) :
    EditFeasible C T w budget ↔ RankingFeasible T w (budget / 2) := by
  sorry

theorem fitch_edit_iff_ranking {V : Type*} (T : Rel V) (w : Weight V)
    (hT : Tournament T) (hw : SymmetricWeight w) (k : ℕ) :
    EditFeasible fitchClass T w (2 * k) ↔ RankingFeasible T w k := by
  sorry

theorem cograph_edit_iff_ranking {V : Type*} (T : Rel V) (w : Weight V)
    (hT : Tournament T) (hw : SymmetricWeight w) (k : ℕ) :
    EditFeasible cographClass T w (2 * k) ↔ RankingFeasible T w k := by
  sorry

theorem optimum_doubles {V : Type*} (C : CotreeClass) (hC : ContainsOrders C)
    (T : Rel V) (w : Weight V) (hT : Tournament T) (hw : SymmetricWeight w)
    (opt : ℕ) (hopt : IsLeast (RankingValues T w) opt) :
    IsLeast (EditValues C T w) (2 * opt) := by
  sorry

theorem approximation_transfer {s : Shape} (T : Rel s.Leaf) (w : Weight s.Leaf)
    (c : Cotree s) (hT : Tournament T) (hw : SymmetricWeight w)
    (p q opt : ℕ) (happrox : q * literalCost T w c ≤ p * (2 * opt)) :
    q * backwardCost T w (round T w c) ≤ p * opt := by
  sorry

theorem approximation_lift {s : Shape} (T : Rel s.Leaf) (w : Weight s.Leaf)
    (c : Cotree s) (hT : Tournament T) (hw : SymmetricWeight w)
    (hc : c.Ordered) (p q opt : ℕ)
    (happrox : q * backwardCost T w c ≤ p * opt) :
    q * literalCost T w c ≤ p * (2 * opt) := by
  sorry

theorem marked_comb_explains (n : ℕ) :
    ∀ x y, (markedComb n).xenology x y = (combOrder n).arc x y := by
  sorry

theorem comb_leaf_count (n : ℕ) : Fintype.card (combShape n).Leaf = n + 1 := by
  sorry

end FitchEditingChallenge
