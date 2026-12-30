module

public import FitchEditing.Editing

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace FitchEditingChallenge
open FitchEditing
open Finset
open scoped Classical

theorem addresses_iff {V : Type}
    [Fintype V] (R : Rel V) : Explained R ↔ Coded R := by
  exact FitchEditing.addresses_iff R

theorem binary_coded {V : Type} {R : Rel V}
    (h : Binary R) : Coded R := by
  exact FitchEditing.binary_coded h

theorem cotree_coded {V : Type} {R : Rel V}
    (h : FitchRelation R) : Coded R := by
  exact FitchEditing.cotree_coded h

theorem coded_models {V : Type} {R : Rel V}
    [Fintype V] [Nonempty V] (h : Coded R) :
    Binary R ∧ FitchRelation R := by
  exact FitchEditing.coded_models h

theorem models_iff {V : Type}
    [Fintype V] [Nonempty V] (R : Rel V) :
    (Explained R ↔ Binary R) ∧ (Explained R ↔ FitchRelation R) := by
  exact FitchEditing.models_iff R

theorem comb_ordered (n : ℕ) : (combOrder n).Ordered := by
  exact FitchEditing.comb_ordered n

theorem marked_comb_explains (n : ℕ) :
    ∀ x y, (markedComb n).xenology x y = (combOrder n).arc x y := by
  exact FitchEditing.marked_comb_explains n

theorem comb_leaf_count (n : ℕ) : Fintype.card (combShape n).Leaf = n + 1 := by
  exact FitchEditing.comb_leaf_count n

theorem ordered_noSeries {s : Shape} (c : Cotree s) (hc : c.Ordered) : c.NoSeries := by
  exact FitchEditing.ordered_noSeries c hc

theorem ordered_fitch {s : Shape} (c : Cotree s) (hc : c.Ordered) : c.Fitch := by
  exact FitchEditing.ordered_fitch c hc

theorem ordered_tournament {s : Shape} (c : Cotree s) (hc : c.Ordered) :
    Tournament c.arc := by
  exact FitchEditing.ordered_tournament c hc

theorem ordered_transitive {s : Shape} (c : Cotree s) (hc : c.Ordered) :
    ∀ x y z, c.arc x y = true → c.arc y z = true → c.arc x z = true := by
  exact FitchEditing.ordered_transitive c hc

theorem order_explained {V : Type} [Fintype V]
    (p : Position V) : Explained (inOrder p) := by
  exact FitchEditing.order_explained p

theorem order_cotree {V : Type} [Fintype V]
    [Nonempty V] (p : Position V) :
    ∃ (s : Shape) (lab : s.Leaf ≃ V) (c : Cotree s),
      c.Ordered ∧ ∀ x y, inOrder p (lab x) (lab y) = c.arc x y := by
  exact FitchEditing.order_cotree p

theorem ordered_position {V : Type} [Fintype V]
    {s : Shape} (lab : s.Leaf ≃ V) (c : Cotree s)
    (ho : c.Ordered) :
    ∃ p : Position V, ∀ i j, inOrder p (lab i) (lab j) = c.arc i j := by
  exact FitchEditing.ordered_position lab c ho

theorem back_partition {a b : Shape} (T : Rel (Shape.fork a b).Leaf)
    (w : Weight (Shape.fork a b).Leaf) (hT : Tournament T) :
    backLR T w + backRL T w = crossWeight w := by
  exact FitchEditing.back_partition T w hT

theorem editCost_eq_literal {s : Shape} (T : Rel s.Leaf) (w : Weight s.Leaf)
    (c : Cotree s) (hT : Tournament T) (hw : SymmetricWeight w) :
    editCost T w c = literalCost T w c := by
  exact FitchEditing.editCost_eq_literal T w c hT hw

theorem round_ordered {s : Shape} (T : Rel s.Leaf) (w : Weight s.Leaf)
    (c : Cotree s) : (round T w c).Ordered := by
  exact FitchEditing.round_ordered T w c

theorem round_literal_le {s : Shape} (T : Rel s.Leaf) (w : Weight s.Leaf)
    (c : Cotree s) (hT : Tournament T) (hw : SymmetricWeight w) :
    literalCost T w (round T w c) ≤ literalCost T w c := by
  exact FitchEditing.round_literal_le T w c hT hw

theorem ordered_cost_twice {s : Shape} (T : Rel s.Leaf) (w : Weight s.Leaf)
    (c : Cotree s) (hT : Tournament T) (hw : SymmetricWeight w)
    (hc : c.Ordered) : literalCost T w c = 2 * backwardCost T w c := by
  exact FitchEditing.ordered_cost_twice T w c hT hw hc

theorem round_feedback_bound {s : Shape} (T : Rel s.Leaf) (w : Weight s.Leaf)
    (c : Cotree s) (hT : Tournament T) (hw : SymmetricWeight w) :
    2 * backwardCost T w (round T w c) ≤ literalCost T w c := by
  exact FitchEditing.round_feedback_bound T w c hT hw

theorem all_budget_equivalence {V : Type*} (C : CotreeClass) (hC : ContainsOrders C)
    (T : Rel V) (w : Weight V) (hT : Tournament T) (hw : SymmetricWeight w)
    (budget : ℕ) :
    EditFeasible C T w budget ↔ RankingFeasible T w (budget / 2) := by
  exact FitchEditing.all_budget_equivalence C hC T w hT hw budget

theorem optimum_doubles {V : Type*} (C : CotreeClass) (hC : ContainsOrders C)
    (T : Rel V) (w : Weight V) (hT : Tournament T) (hw : SymmetricWeight w)
    (opt : ℕ) (hopt : IsLeast (RankingValues T w) opt) :
    IsLeast (EditValues C T w) (2 * opt) := by
  exact FitchEditing.optimum_doubles C hC T w hT hw opt hopt

theorem fitch_edit_iff_ranking {V : Type*} (T : Rel V) (w : Weight V)
    (hT : Tournament T) (hw : SymmetricWeight w) (k : ℕ) :
    EditFeasible fitchClass T w (2 * k) ↔ RankingFeasible T w k := by
  exact FitchEditing.fitch_edit_iff_ranking T w hT hw k

theorem cograph_edit_iff_ranking {V : Type*} (T : Rel V) (w : Weight V)
    (hT : Tournament T) (hw : SymmetricWeight w) (k : ℕ) :
    EditFeasible cographClass T w (2 * k) ↔ RankingFeasible T w k := by
  exact FitchEditing.cograph_edit_iff_ranking T w hT hw k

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

theorem charge_pull {V : Type} [Fintype V] {s : Shape}
    (T R : Rel V) (w : Weight V) (lab : s.Leaf ≃ V) (c : Cotree s)
    (same : ∀ x y, R (lab x) (lab y) = c.arc x y) :
    literalCost (pull lab T) (pull lab w) c = charge T R w := by
  exact FitchEditing.charge_pull T R w lab c same

theorem backward_equal {V : Type} [Fintype V] {s : Shape}
    (T : Rel V) (w : Weight V) (hw : SymmetricWeight w)
    (p : Position V) (lab : s.Leaf ≃ V) (c : Cotree s)
    (eq : ∀ x y, inOrder p (lab x) (lab y) = c.arc x y) :
    backwardCost (pull lab T) (pull lab w) c = reversals T w p := by
  exact FitchEditing.backward_equal T w hw p lab c eq

theorem ranking_fast {V : Type} [Fintype V]
    [Nonempty V] (T : Rel V) (w : Weight V) (hw : SymmetricWeight w)
    (k : ℕ) : RankingFeasible T w k ↔ FAST T w k := by
  exact FitchEditing.ranking_fast T w hw k

theorem address_edits {V : Type} [Fintype V]
    [Nonempty V] (T : Rel V) (w : Weight V) (b : ℕ) :
    Edits T w b ↔ EditFeasible fitchClass T w b := by
  exact FitchEditing.address_edits T w b

theorem edits_fast {V : Type} [Fintype V]
    (T : Rel V) (w : Weight V) (hT : Tournament T)
    (hw : SymmetricWeight w) (b : ℕ) : Edits T w b ↔ FAST T w (b / 2) := by
  exact FitchEditing.edits_fast T w hT hw b

theorem charge_split {V : Type} [Fintype V]
    (T R : Rel V) (w : Weight V) :
    charge T R w = difference T R w + difference R T w := by
  exact FitchEditing.charge_split T R w

theorem order_changes {V : Type} {T : Rel V} {w : Weight V} [Fintype V]
    (hT : Tournament T) (hw : SymmetricWeight w) (p : Position V) :
    difference T (inOrder p) w = reversals T w p ∧
    difference (inOrder p) T w = reversals T w p := by
  exact FitchEditing.order_changes hT hw p

theorem caps_upper {V : Type} {T : Rel V} {w : Weight V} [Fintype V] {j k : ℕ}
    (hT : Tournament T) (hw : SymmetricWeight w) (h : FAST T w (min j k)) :
    Caps T w j k := by
  exact FitchEditing.caps_upper hT hw h

theorem caps_lower {V : Type} {T : Rel V} {w : Weight V} [Fintype V] {j k : ℕ}
    (hT : Tournament T) (hw : SymmetricWeight w) (h : Caps T w j k) :
    FAST T w ((j+k) / 2) := by
  exact FitchEditing.caps_lower hT hw h

theorem caps_fast {V : Type} [Fintype V]
    (T : Rel V) (w : Weight V) (hT : Tournament T)
    (hw : SymmetricWeight w) (k : ℕ) : Caps T w k k ↔ FAST T w k := by
  exact FitchEditing.caps_fast T w hT hw k

theorem balanced_caps {V : Type} [Fintype V]
    (T : Rel V) (w : Weight V) (hT : Tournament T)
    (hw : SymmetricWeight w) (j k : ℕ) (a : j ≤ k+1) (b : k ≤ j+1) :
    Caps T w j k ↔ FAST T w (min j k) := by
  exact FitchEditing.balanced_caps T w hT hw j k a b

theorem attained {V : Type} [Fintype V]
    (T : Rel V) (w : Weight V) (hT : Tournament T) (hw : SymmetricWeight w) :
    ∃ p : Position V, Explained (inOrder p) ∧
      (∀ q, reversals T w p ≤ reversals T w q) ∧
      difference T (inOrder p) w = reversals T w p ∧
      difference (inOrder p) T w = reversals T w p ∧
      charge T (inOrder p) w = 2 * reversals T w p ∧
      ∀ R, Explained R → charge T (inOrder p) w ≤ charge T R w ∧
        reversals T w p ≤ max (difference T R w) (difference R T w) := by
  exact FitchEditing.attained T w hT hw

end FitchEditingChallenge
