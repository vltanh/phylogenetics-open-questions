import FitchEditing.Main

/-! Independent solution module; source-reviewed, not compiled. -/

namespace FitchEditingChallenge

open FitchEditing

theorem editCost_eq_literal {s : Shape} (T : Rel s.Leaf) (w : Weight s.Leaf)
    (c : Cotree s) (hT : Tournament T) (hw : SymmetricWeight w) :
    editCost T w c = literalCost T w c := by
  exact FitchEditing.editCost_eq_literal T w c hT hw

theorem round_ordered {s : Shape} (T : Rel s.Leaf) (w : Weight s.Leaf)
    (c : Cotree s) : (round T w c).Ordered := by
  exact FitchEditing.round_ordered T w c

theorem ordered_tournament {s : Shape} (c : Cotree s) (hc : c.Ordered) :
    Tournament c.arc := by
  exact FitchEditing.ordered_tournament c hc

theorem ordered_transitive {s : Shape} (c : Cotree s) (hc : c.Ordered) :
    ∀ x y z, c.arc x y = true → c.arc y z = true → c.arc x z = true := by
  exact FitchEditing.ordered_transitive c hc

theorem round_literal_le {s : Shape} (T : Rel s.Leaf) (w : Weight s.Leaf)
    (c : Cotree s) (hT : Tournament T) (hw : SymmetricWeight w) :
    literalCost T w (round T w c) ≤ literalCost T w c := by
  exact FitchEditing.round_literal_le T w c hT hw

theorem ordered_cost_twice {s : Shape} (T : Rel s.Leaf) (w : Weight s.Leaf)
    (c : Cotree s) (hT : Tournament T) (hw : SymmetricWeight w)
    (hc : c.Ordered) : literalCost T w c = 2 * backwardCost T w c := by
  exact FitchEditing.ordered_cost_twice T w c hT hw hc

theorem all_budget_equivalence {V : Type*} (C : CotreeClass) (hC : ContainsOrders C)
    (T : Rel V) (w : Weight V) (hT : Tournament T) (hw : SymmetricWeight w)
    (budget : ℕ) :
    EditFeasible C T w budget ↔ RankingFeasible T w (budget / 2) := by
  exact FitchEditing.all_budget_equivalence C hC T w hT hw budget

theorem fitch_edit_iff_ranking {V : Type*} (T : Rel V) (w : Weight V)
    (hT : Tournament T) (hw : SymmetricWeight w) (k : ℕ) :
    EditFeasible fitchClass T w (2 * k) ↔ RankingFeasible T w k := by
  exact FitchEditing.fitch_edit_iff_ranking T w hT hw k

theorem cograph_edit_iff_ranking {V : Type*} (T : Rel V) (w : Weight V)
    (hT : Tournament T) (hw : SymmetricWeight w) (k : ℕ) :
    EditFeasible cographClass T w (2 * k) ↔ RankingFeasible T w k := by
  exact FitchEditing.cograph_edit_iff_ranking T w hT hw k

theorem optimum_doubles {V : Type*} (C : CotreeClass) (hC : ContainsOrders C)
    (T : Rel V) (w : Weight V) (hT : Tournament T) (hw : SymmetricWeight w)
    (opt : ℕ) (hopt : IsLeast (RankingValues T w) opt) :
    IsLeast (EditValues C T w) (2 * opt) := by
  exact FitchEditing.optimum_doubles C hC T w hT hw opt hopt

theorem approximation_transfer {s : Shape} (T : Rel s.Leaf) (w : Weight s.Leaf)
    (c : Cotree s) (hT : Tournament T) (hw : SymmetricWeight w)
    (p q opt : ℕ) (happrox : q * literalCost T w c ≤ p * (2 * opt)) :
    q * backwardCost T w (round T w c) ≤ p * opt := by
  exact FitchEditing.approximation_transfer T w c hT hw p q opt happrox

theorem approximation_lift {s : Shape} (T : Rel s.Leaf) (w : Weight s.Leaf)
    (c : Cotree s) (hT : Tournament T) (hw : SymmetricWeight w)
    (hc : c.Ordered) (p q opt : ℕ)
    (happrox : q * backwardCost T w c ≤ p * opt) :
    q * literalCost T w c ≤ p * (2 * opt) := by
  exact FitchEditing.approximation_lift T w c hT hw hc p q opt happrox

theorem marked_comb_explains (n : ℕ) :
    ∀ x y, (markedComb n).xenology x y = (combOrder n).arc x y := by
  exact FitchEditing.marked_comb_explains n

theorem comb_leaf_count (n : ℕ) : Fintype.card (combShape n).Leaf = n + 1 := by
  exact FitchEditing.comb_leaf_count n

end FitchEditingChallenge
