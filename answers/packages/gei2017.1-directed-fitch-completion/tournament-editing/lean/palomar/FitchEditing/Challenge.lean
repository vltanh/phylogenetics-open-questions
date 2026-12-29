module

public import FitchEditing.ModelDefs

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace FitchEditingChallenge
open FitchEditing
open Finset
open scoped Classical

theorem addresses_iff {V : Type}
    [Fintype V] (R : Rel V) : Explained R ↔ Coded R := by
  sorry

theorem binary_coded {V : Type} {R : Rel V}
    (h : Binary R) : Coded R := by
  sorry

theorem cotree_coded {V : Type} {R : Rel V}
    (h : FitchRelation R) : Coded R := by
  sorry

theorem coded_models {V : Type} {R : Rel V}
    [Fintype V] [Nonempty V] (h : Coded R) :
    Binary R ∧ FitchRelation R := by
  sorry

theorem models_iff {V : Type}
    [Fintype V] [Nonempty V] (R : Rel V) :
    (Explained R ↔ Binary R) ∧ (Explained R ↔ FitchRelation R) := by
  sorry

theorem comb_ordered (n : ℕ) : (combOrder n).Ordered := by
  sorry

theorem marked_comb_explains (n : ℕ) :
    ∀ x y, (markedComb n).xenology x y = (combOrder n).arc x y := by
  sorry

theorem comb_leaf_count (n : ℕ) : Fintype.card (combShape n).Leaf = n + 1 := by
  sorry

theorem ordered_noSeries {s : Shape} (c : Cotree s) (hc : c.Ordered) : c.NoSeries := by
  sorry

theorem ordered_fitch {s : Shape} (c : Cotree s) (hc : c.Ordered) : c.Fitch := by
  sorry

theorem ordered_tournament {s : Shape} (c : Cotree s) (hc : c.Ordered) :
    Tournament c.arc := by
  sorry

theorem ordered_transitive {s : Shape} (c : Cotree s) (hc : c.Ordered) :
    ∀ x y z, c.arc x y = true → c.arc y z = true → c.arc x z = true := by
  sorry

theorem order_explained {V : Type} [Fintype V]
    (p : Position V) : Explained (inOrder p) := by
  sorry

theorem order_cotree {V : Type} [Fintype V]
    [Nonempty V] (p : Position V) :
    ∃ (s : Shape) (lab : s.Leaf ≃ V) (c : Cotree s),
      c.Ordered ∧ ∀ x y, inOrder p (lab x) (lab y) = c.arc x y := by
  sorry

theorem ordered_position {V : Type} [Fintype V]
    {s : Shape} (lab : s.Leaf ≃ V) (c : Cotree s)
    (ho : c.Ordered) :
    ∃ p : Position V, ∀ i j, inOrder p (lab i) (lab j) = c.arc i j := by
  sorry

theorem back_partition {a b : Shape} (T : Rel (Shape.fork a b).Leaf)
    (w : Weight (Shape.fork a b).Leaf) (hT : Tournament T) :
    backLR T w + backRL T w = crossWeight w := by
  sorry

theorem editCost_eq_literal {s : Shape} (T : Rel s.Leaf) (w : Weight s.Leaf)
    (c : Cotree s) (hT : Tournament T) (hw : SymmetricWeight w) :
    editCost T w c = literalCost T w c := by
  sorry

theorem round_ordered {s : Shape} (T : Rel s.Leaf) (w : Weight s.Leaf)
    (c : Cotree s) : (round T w c).Ordered := by
  sorry

theorem round_literal_le {s : Shape} (T : Rel s.Leaf) (w : Weight s.Leaf)
    (c : Cotree s) (hT : Tournament T) (hw : SymmetricWeight w) :
    literalCost T w (round T w c) ≤ literalCost T w c := by
  sorry

theorem ordered_cost_twice {s : Shape} (T : Rel s.Leaf) (w : Weight s.Leaf)
    (c : Cotree s) (hT : Tournament T) (hw : SymmetricWeight w)
    (hc : c.Ordered) : literalCost T w c = 2 * backwardCost T w c := by
  sorry

theorem round_feedback_bound {s : Shape} (T : Rel s.Leaf) (w : Weight s.Leaf)
    (c : Cotree s) (hT : Tournament T) (hw : SymmetricWeight w) :
    2 * backwardCost T w (round T w c) ≤ literalCost T w c := by
  sorry

theorem all_budget_equivalence {V : Type*} (C : CotreeClass) (hC : ContainsOrders C)
    (T : Rel V) (w : Weight V) (hT : Tournament T) (hw : SymmetricWeight w)
    (budget : ℕ) :
    EditFeasible C T w budget ↔ RankingFeasible T w (budget / 2) := by
  sorry

theorem optimum_doubles {V : Type*} (C : CotreeClass) (hC : ContainsOrders C)
    (T : Rel V) (w : Weight V) (hT : Tournament T) (hw : SymmetricWeight w)
    (opt : ℕ) (hopt : IsLeast (RankingValues T w) opt) :
    IsLeast (EditValues C T w) (2 * opt) := by
  sorry

theorem fitch_edit_iff_ranking {V : Type*} (T : Rel V) (w : Weight V)
    (hT : Tournament T) (hw : SymmetricWeight w) (k : ℕ) :
    EditFeasible fitchClass T w (2 * k) ↔ RankingFeasible T w k := by
  sorry

theorem cograph_edit_iff_ranking {V : Type*} (T : Rel V) (w : Weight V)
    (hT : Tournament T) (hw : SymmetricWeight w) (k : ℕ) :
    EditFeasible cographClass T w (2 * k) ↔ RankingFeasible T w k := by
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

theorem charge_pull {V : Type} [Fintype V] {s : Shape}
    (T R : Rel V) (w : Weight V) (lab : s.Leaf ≃ V) (c : Cotree s)
    (same : ∀ x y, R (lab x) (lab y) = c.arc x y) :
    literalCost (pull lab T) (pull lab w) c = charge T R w := by
  sorry

theorem backward_equal {V : Type} [Fintype V] {s : Shape}
    (T : Rel V) (w : Weight V) (hw : SymmetricWeight w)
    (p : Position V) (lab : s.Leaf ≃ V) (c : Cotree s)
    (eq : ∀ x y, inOrder p (lab x) (lab y) = c.arc x y) :
    backwardCost (pull lab T) (pull lab w) c = reversals T w p := by
  sorry

theorem ranking_fast {V : Type} [Fintype V]
    [Nonempty V] (T : Rel V) (w : Weight V) (hw : SymmetricWeight w)
    (k : ℕ) : RankingFeasible T w k ↔ FAST T w k := by
  sorry

theorem address_edits {V : Type} [Fintype V]
    [Nonempty V] (T : Rel V) (w : Weight V) (b : ℕ) :
    Edits T w b ↔ EditFeasible fitchClass T w b := by
  sorry

theorem edits_fast {V : Type} [Fintype V]
    (T : Rel V) (w : Weight V) (hT : Tournament T)
    (hw : SymmetricWeight w) (b : ℕ) : Edits T w b ↔ FAST T w (b / 2) := by
  sorry

theorem charge_split {V : Type} [Fintype V]
    (T R : Rel V) (w : Weight V) :
    charge T R w = difference T R w + difference R T w := by
  sorry

theorem order_changes {V : Type} {T : Rel V} {w : Weight V} [Fintype V]
    (hT : Tournament T) (hw : SymmetricWeight w) (p : Position V) :
    difference T (inOrder p) w = reversals T w p ∧
    difference (inOrder p) T w = reversals T w p := by
  sorry

theorem caps_upper {V : Type} {T : Rel V} {w : Weight V} [Fintype V] {j k : ℕ}
    (hT : Tournament T) (hw : SymmetricWeight w) (h : FAST T w (min j k)) :
    Caps T w j k := by
  sorry

theorem caps_lower {V : Type} {T : Rel V} {w : Weight V} [Fintype V] {j k : ℕ}
    (hT : Tournament T) (hw : SymmetricWeight w) (h : Caps T w j k) :
    FAST T w ((j+k) / 2) := by
  sorry

theorem caps_fast {V : Type} [Fintype V]
    (T : Rel V) (w : Weight V) (hT : Tournament T)
    (hw : SymmetricWeight w) (k : ℕ) : Caps T w k k ↔ FAST T w k := by
  sorry

theorem balanced_caps {V : Type} [Fintype V]
    (T : Rel V) (w : Weight V) (hT : Tournament T)
    (hw : SymmetricWeight w) (j k : ℕ) (a : j ≤ k+1) (b : k ≤ j+1) :
    Caps T w j k ↔ FAST T w (min j k) := by
  sorry

theorem attained {V : Type} [Fintype V]
    (T : Rel V) (w : Weight V) (hT : Tournament T) (hw : SymmetricWeight w) :
    ∃ p : Position V, Explained (inOrder p) ∧
      (∀ q, reversals T w p ≤ reversals T w q) ∧
      difference T (inOrder p) w = reversals T w p ∧
      difference (inOrder p) T w = reversals T w p ∧
      charge T (inOrder p) w = 2 * reversals T w p ∧
      ∀ R, Explained R → charge T (inOrder p) w ≤ charge T R w ∧
        reversals T w p ≤ max (difference T R w) (difference R T w) := by
  sorry

end FitchEditingChallenge
