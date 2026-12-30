module

public import Regularization

@[expose] public section

namespace RegularizationChallenge
open Regularization
open Finset

theorem unique_minimal_iff {Leaf : Type*} (G : DAG Leaf) (A : Finset Leaf) (v : G.Vertex) :
    G.IsLCA A v ↔ Minimal (fun w => w ∈ G.ancestors A) v ∧
      ∀ w, Minimal (fun t => t ∈ G.ancestors A) w → w = v := by
  exact Regularization.unique_minimal_iff G A v

theorem row_spec {Leaf : Type*} [Fintype Leaf] [DecidableEq Leaf] (G : DAG Leaf) (p : PairMask Leaf)
    (a : Finset Leaf) :
    G.table p = some a ↔ ∃ v, G.IsLCA p.val v ∧ G.cluster v = a := by
  exact Regularization.row_spec G p a

theorem table_closed {Leaf : Type*} [Fintype Leaf] [DecidableEq Leaf]
    (G : DAG Leaf) : Closed G.table := by
  exact Regularization.table_closed G

theorem sparse_readout {Leaf : Type*} [Fintype Leaf] [DecidableEq Leaf] (G : DAG Leaf)
    (p q : PairMask Leaf) :
    Sparse G.table p q ↔ G.sparse p q := by
  exact Regularization.sparse_readout G p q

theorem graph_exact {Leaf : Type*} [Fintype Leaf] [DecidableEq Leaf]
    (G : DAG Leaf) : ExactView G.sparse G.table := by
  exact Regularization.graph_exact G

theorem table_realization {Leaf : Type*} [DecidableEq Leaf] [Fintype Leaf] (t : MaskTable Leaf) :
    Closed t ↔ ∃ G : DAG Leaf, G.table = t := by
  exact Regularization.table_realization t

theorem exact_realization {Leaf : Type*} [Fintype Leaf] [DecidableEq Leaf]
    (view : PairMask Leaf → PairMask Leaf → Prop)
    (t : MaskTable Leaf) :
    ExactView view t ↔ ∃ G : DAG Leaf, G.sparse = view ∧ G.table = t := by
  exact Regularization.exact_realization view t

theorem retained_isomorphism {Leaf : Type*} [Fintype Leaf] [DecidableEq Leaf] (G H : DAG Leaf) :
    G.regIso H ↔ ClusterFamily G.table = ClusterFamily H.table := by
  exact Regularization.retained_isomorphism G H

theorem full_iff_table {Leaf : Type*} [Fintype Leaf] [DecidableEq Leaf]
    (G H : DAG Leaf) : G.full = H.full ↔ G.table = H.table := by
  exact Regularization.full_iff_table G H

theorem anchored_comparison_equivalence {Leaf : Type*} [DecidableEq Leaf] (table : MaskTable Leaf)
    (valid : Closed table)
    {p q : PairMask Leaf} {a b : Finset Leaf}
    (hp : table p = some a) (hq : table q = some b) :
    p.val ⊆ b ↔ a ⊆ b := by
  exact Regularization.anchored_comparison_equivalence table valid hp hq

theorem sparse_observation_forces_mask_containment {Leaf : Type*} [DecidableEq Leaf]
    {table : MaskTable Leaf}
    {p q : PairMask Leaf} (comparison : Sparse table p q) (target : Finset Leaf)
    (hq : table q = some target) : p.val ⊆ target := by
  exact Regularization.sparse_observation_forces_mask_containment comparison target hq

theorem horn_closed_under_intersection {Leaf : Type*} [DecidableEq Leaf] {table : MaskTable Leaf}
    {a b : Finset Leaf}
    (ha : Obeys table a) (hb : Obeys table b) : Obeys table (a ∩ b) := by
  exact Regularization.horn_closed_under_intersection ha hb

theorem least_horn_mask {Leaf : Type*} [DecidableEq Leaf] [Fintype Leaf] (table : MaskTable Leaf)
    {seed target : Finset Leaf}
    (contains : seed ⊆ target) (valid : Obeys table target) :
    CloseWith (Obeys table) seed ⊆ target := by
  exact Regularization.least_horn_mask table contains valid

theorem leastTable_closed {Leaf : Type*} [DecidableEq Leaf] [Fintype Leaf]
    (view : PairMask Leaf → PairMask Leaf → Prop) :
    Closed (leastTable view) := by
  exact Regularization.leastTable_closed view

theorem leastTable_forced {Leaf : Type*} [DecidableEq Leaf] [Fintype Leaf]
    {view : PairMask Leaf → PairMask Leaf → Prop} {table : MaskTable Leaf}
    (h : ExactView view table) : Extends (leastTable view) table := by
  exact Regularization.leastTable_forced h

theorem leastTable_exact_of_exists {Leaf : Type*} [DecidableEq Leaf] [Fintype Leaf]
    {view : PairMask Leaf → PairMask Leaf → Prop}
    {table : MaskTable Leaf} (h : ExactView view table) : ExactView view (leastTable view) := by
  exact Regularization.leastTable_exact_of_exists h

theorem exact_consistency {Leaf : Type*} [Fintype Leaf] [DecidableEq Leaf]
    (view : PairMask Leaf → PairMask Leaf → Prop) :
    (∃ G : DAG Leaf, G.sparse = view) ↔ ExactView view (leastTable view) := by
  exact Regularization.exact_consistency view

theorem unsupported_pair_mask_is_new {Leaf : Type*} [DecidableEq Leaf] {table : MaskTable Leaf}
    {p : PairMask Leaf}
    (valid : Anchored table) (unsupported : table p = none) : p.val ∉ ClusterFamily table := by
  exact Regularization.unsupported_pair_mask_is_new valid unsupported

theorem missing_support_invisible_iff {Leaf : Type*} [DecidableEq Leaf] {table : MaskTable Leaf}
    {p : PairMask Leaf}
    (missing : table p = none) :
    (∀ q r, Sparse (AddSupport table p) q r ↔ Sparse table q r) ↔
      ∀ q b, table q = some b → (p.val ∩ q.val).card = 1 → ¬ p.val ⊆ b := by
  exact Regularization.missing_support_invisible_iff missing

theorem support_possible {Leaf : Type*} [DecidableEq Leaf] [Fintype Leaf]
    (view : PairMask Leaf → PairMask Leaf → Prop)
    (p : PairMask Leaf) (missing : leastTable view p = none) :
    ExactView view (AddSupport (leastTable view) p) ↔
      ∃ other a, ExactView view other ∧ other p = some a := by
  exact Regularization.support_possible view p missing

theorem jointly_possible {Leaf : Type*} [DecidableEq Leaf] [Fintype Leaf]
    (view : PairMask Leaf → PairMask Leaf → Prop)
    (hc : ExactView view (leastTable view)) (ps : Finset (PairMask Leaf))
    (fresh : ∀ p ∈ ps, leastTable view p = none) :
    ExactView view (addPairs (leastTable view) ps) ↔
      ∀ p ∈ ps, ExactView view (AddSupport (leastTable view) p) := by
  exact Regularization.jointly_possible view hc ps fresh

theorem support_families {Leaf : Type*} [DecidableEq Leaf] [Fintype Leaf]
    (view : PairMask Leaf → PairMask Leaf → Prop)
    (ps qs : Finset (PairMask Leaf))
    (hp : ∀ p ∈ ps, leastTable view p = none)
    (hq : ∀ q ∈ qs, leastTable view q = none)
    (vp : ExactView view (addPairs (leastTable view) ps))
    (vq : ExactView view (addPairs (leastTable view) qs)) :
    ClusterFamily (addPairs (leastTable view) ps) =
      ClusterFamily (addPairs (leastTable view) qs) ↔ ps = qs := by
  exact Regularization.support_families view ps qs hp hq vp vq

theorem support_spectrum {Leaf : Type*} [Fintype Leaf] [DecidableEq Leaf]
    (view : PairMask Leaf → PairMask Leaf → Prop)
    (hc : ExactView view (leastTable view)) (ps : Finset (PairMask Leaf))
    (fresh : ∀ p ∈ ps, leastTable view p = none) :
    (∃ G : DAG Leaf, G.sparse = view ∧
      ∀ p, G.table p ≠ none ↔ leastTable view p ≠ none ∨ p ∈ ps) ↔
        ∀ p ∈ ps, ExactView view (AddSupport (leastTable view) p) := by
  exact Regularization.support_spectrum view hc ps fresh

theorem one_extra_rule_closure {Leaf : Type*} [DecidableEq Leaf] [Fintype Leaf] (table : MaskTable Leaf)
    (p : PairMask Leaf)
    (x : Leaf) (old : Finset Leaf) (closed : Obeys table old) :
    CloseWith (Enable table p x) old =
      if p.val ⊆ old then CloseWith (Obeys table) (insert x old) else old := by
  exact Regularization.one_extra_rule_closure table p x old closed

theorem changed_mask_contains_new_leaf {Leaf : Type*} [DecidableEq Leaf] [Fintype Leaf]
    (table : MaskTable Leaf) (p : PairMask Leaf)
    (x : Leaf) {old : Finset Leaf} (closed : Obeys table old)
    (changed : CloseWith (Enable table p x) old ≠ old) :
    x ∈ CloseWith (Enable table p x) old := by
  exact Regularization.changed_mask_contains_new_leaf table p x closed changed

theorem new_leaf_removes_old_cluster {Leaf : Type*} [DecidableEq Leaf] {table expanded : MaskTable Leaf}
    {old : Finset Leaf} {x : Leaf} (old_size : 2 ≤ old.card) (fresh : x ∉ old)
    (same : SameSupport table expanded)
    (originalsChange : ∀ p, table p = some old → expanded p ≠ some old)
    (changedContains : ∀ p a b, table p = some a → expanded p = some b →
      a ≠ b → x ∈ b) : old ∉ ClusterFamily expanded := by
  exact Regularization.new_leaf_removes_old_cluster old_size fresh same originalsChange changedContains

theorem membership_possible {Leaf : Type*} [DecidableEq Leaf] [Fintype Leaf]
    (view : PairMask Leaf → PairMask Leaf → Prop)
    (p : PairMask Leaf) (a : Finset Leaf) (ha : leastTable view p = some a) (x : Leaf) :
    ExactView view (Expand (leastTable view) p x) ↔
      ∃ other b, ExactView view other ∧ other p = some b ∧ x ∈ b := by
  exact Regularization.membership_possible view p a ha x

theorem same_support_and_masks_fix_cluster_family {Leaf : Type*} [DecidableEq Leaf]
    (first second : MaskTable Leaf)
    (same : SameSupport first second)
    (sameMask : ∀ p a b, first p = some a → second p = some b → a = b) :
    ClusterFamily first = ClusterFamily second := by
  exact Regularization.same_support_and_masks_fix_cluster_family first second same sameMask

theorem exact_sparse_uniqueness_criterion {Leaf : Type*} [DecidableEq Leaf] [Fintype Leaf]
    (view : PairMask Leaf → PairMask Leaf → Prop) (least : MaskTable Leaf)
    (leastValid : ExactView view least)
    (forced : ∀ other, ExactView view other → Extends least other) :
    (∀ other, ExactView view other → ClusterFamily other = ClusterFamily least) ↔
      (∀ p, least p = none → ¬ ExactView view (AddSupport least p)) ∧
      (∀ p a x, least p = some a → x ∉ a → ¬ ExactView view (Expand least p x)) := by
  exact Regularization.exact_sparse_uniqueness_criterion view least leastValid forced

theorem least_table_uniqueness {Leaf : Type*} [DecidableEq Leaf] [Fintype Leaf]
    (view : PairMask Leaf → PairMask Leaf → Prop)
    (consistent : ∃ table, ExactView view table) :
    (∀ other, ExactView view other → ClusterFamily other = ClusterFamily (leastTable view)) ↔
      (∀ p, leastTable view p = none → ¬ ExactView view (AddSupport (leastTable view) p)) ∧
      (∀ p a x, leastTable view p = some a → x ∉ a →
        ¬ ExactView view (Expand (leastTable view) p x)) := by
  exact Regularization.least_table_uniqueness view consistent

theorem no_change_forces_table {Leaf : Type*} [DecidableEq Leaf] [Fintype Leaf]
    (view : PairMask Leaf → PairMask Leaf → Prop)
    (h : NoChange view) (other : MaskTable Leaf) (ho : ExactView view other) :
    other = leastTable view := by
  exact Regularization.no_change_forces_table view h other ho

theorem regularization_criterion {Leaf : Type*} [Fintype Leaf] [DecidableEq Leaf] (G : DAG Leaf) :
    (∀ H : DAG Leaf, H.sparse = G.sparse → H.regIso G) ↔ NoChange G.sparse := by
  exact Regularization.regularization_criterion G

theorem full_criterion {Leaf : Type*} [Fintype Leaf] [DecidableEq Leaf] (G : DAG Leaf) :
    (∀ H : DAG Leaf, H.sparse = G.sparse → H.full = G.full) ↔ NoChange G.sparse := by
  exact Regularization.full_criterion G

end RegularizationChallenge
