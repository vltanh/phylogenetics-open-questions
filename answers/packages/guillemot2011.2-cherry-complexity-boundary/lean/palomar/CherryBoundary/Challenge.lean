module

public import CherryBoundary.Defs

@[expose] public section


namespace CherryBoundaryChallenge

open CherryBoundary
open scoped BigOperators

theorem common_anchor_lower {α : Type} [Fintype α] [DecidableEq α] (E : α → α → Prop) (hl : ∀ u, ¬ E u u)
    (t : BTree (Option α)) (hc : t.Covers) (hd : AnchorConsistent E t) :
    Colorable E (t.duplications + 1) := by
  sorry

theorem common_anchor_upper {α : Type} [Fintype α] [DecidableEq α] {E : α → α → Prop} (c : OrderedColoring E) :
    ∃ t : BTree (Option α), t.Covers ∧ AnchorConsistent E t ∧
      (∀ u : α, t.mult (some u) = 1) ∧
      t.duplications = Fintype.card c.Color - 1 ∧ t.cherries ≤ Fintype.card c.Color := by
  sorry

theorem common_anchor_iff {α : Type} [Fintype α] [DecidableEq α] (E : α → α → Prop) (hl : ∀ u, ¬ E u u) (k : ℕ) :
    TreeBudget E k ↔ Colorable E (k + 1) := by
  sorry

theorem anchor_normal_form {α : Type} [Fintype α] [DecidableEq α] (E : α → α → Prop) (hl : ∀ u, ¬ E u u)
    (t : BTree (Option α)) (hc : t.Covers) (hd : AnchorConsistent E t) :
    ∃ t' : BTree (Option α), t'.Covers ∧ AnchorConsistent E t' ∧
      (∀ u : α, t'.mult (some u) = 1) ∧
      t'.duplications ≤ t.duplications ∧ t'.cherries ≤ t.duplications + 1 := by
  sorry

theorem minimum_values {α : Type} [Fintype α] [DecidableEq α] (E : α → α → Prop) (hl : ∀ u, ¬ E u u) :
    ∃ q : ℕ, 0 < q ∧ IsLeast {r : ℕ | Colorable E r} q ∧
      IsLeast {k : ℕ | TreeBudget E k} (q - 1) := by
  sorry

theorem two_cherry_iff {α : Type} [Fintype α] [DecidableEq α] (E : α → α → Prop) (hl : ∀ u, ¬ E u u) :
    CherryBudget E 1 2 ↔ Colorable E 2 := by
  sorry

theorem approximation_palette_bound {α : Type} [Fintype α] [DecidableEq α]
    (E : α → α → Prop) (hl : ∀ u, ¬ E u u)
    (t : BTree (Option α)) (hc : t.Covers) (hd : AnchorConsistent E t)
    (q : ℕ) (rho : ℝ) (hrho : 1 ≤ rho)
    (hcost : (t.duplications : ℝ) ≤ rho * ((q : ℝ) - 1)) :
    ∃ c : OrderedColoring E, (Fintype.card c.Color : ℝ) ≤ rho * (q : ℝ) := by
  sorry

theorem caterpillar_pair_encoding {α : Type} [DecidableEq α] (s : List α) (a x y z : α) (hxy : x ≠ y) :
    (BTree.chain s (.leaf a)).Displays x y z ↔
      Before (s ++ [a]) z x ∧ Before (s ++ [a]) z y := by
  sorry

theorem caterpillar_duplication_encoding {α : Type} [DecidableEq α] [Fintype α] (s : List α) (a : α) :
    (BTree.chain s (.leaf a)).duplications = ∑ b : α, ((s ++ [a]).count b - 1) := by
  sorry

end CherryBoundaryChallenge
