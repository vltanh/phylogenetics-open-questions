module

public import TripletMax.Optimal
public import TripletMax.Common

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace TripletMaxChallenge
open TripletMax
open Finset
open scoped Classical

theorem lca_nontrivial_ne_leaf (t : Tree) (ht : WellFormed t)
    (A : Finset ℕ) (a b : ℕ) (ha : a ∈ A) (hb : b ∈ A)
    (hab : a ≠ b) (hA : A ⊆ leaves t) : lca t A ≠ lca t {a} := by
  exact TripletMax.lca_nontrivial_ne_leaf t ht A a b ha hb hab hA

theorem lca_trichotomy (t : Tree) (ht : WellFormed t) (a b c : ℕ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ leaves t) (hb : b ∈ leaves t) (hc : c ∈ leaves t) :
    LcaTrichotomy (lca t {a, b}) (lca t {a, c})
      (lca t {b, c}) (lca t {a, b, c}) := by
  exact TripletMax.lca_trichotomy t ht a b c hab hac hbc ha hb hc

theorem depth_count {A : Clade} {t : Tree}
    (ht : WellFormed t) (a : A.Nonempty) :
    (∑ C ∈ clusters t, if A ⊆ C then 1 else 0) =
    depth t A + if A ⊆ leaves t then 1 else 0 := by
  exact TripletMax.depth_count ht a

theorem separated_iff {A B : Clade} {t : Tree}
    (ht : WellFormed t) (a : A.Nonempty) (ab : A ⊆ B)
    (sub : B ⊆ leaves t) :
    lca t A ≠ lca t B ↔ ∃ C ∈ clusters t, A ⊆ C ∧ ¬B ⊆ C := by
  exact TripletMax.separated_iff ht a ab sub

theorem reconciliation_identity (c : Goal) (t : Tree) (P : Family)
    (ht : WellFormed t) (hc : c ≠ .RF) :
    total c t P + debit c P = utility (dcWeight c) (dupWeight c) t P := by
  exact TripletMax.reconciliation_identity c t P ht hc

theorem rf_family (P : Family) (t : Tree) : total .RF t P = sumRF t P := by
  exact TripletMax.rf_family P t

theorem dup_eq_mismatch (t : Tree) (q : Triple) (r : Resolution)
    (ht : WellFormed t) (hq : q.labels ⊆ leaves t) :
    dup t q r = if r = induced t q then 0 else 1 := by
  exact TripletMax.dup_eq_mismatch t q r ht hq

theorem tinyRF_eq (r s : Resolution) : tinyRF r s = if r = s then 0 else 2 := by
  exact TripletMax.tinyRF_eq r s

theorem rf_eq_twice_dup (t : Tree) (q : Triple) (r : Resolution)
    (ht : WellFormed t) (hq : q.labels ⊆ leaves t) :
    rf t q r = 2 * dup t q r := by
  exact TripletMax.rf_eq_twice_dup t q r ht hq

theorem pruned_triplet (t : Tree) (q : Triple) (ht : WellFormed t)
    (sub : q.labels ⊆ leaves t) :
    restriction t q.labels = clusters (gene q (induced t q)) := by
  exact TripletMax.pruned_triplet t q ht sub

theorem local_table (c : Goal) (q : Triple) (s r : Resolution) :
    eventCost c (gene q s) (gene q r) =
      baseCost c + slope c * (if r = s then 0 else 1) := by
  exact TripletMax.local_table c q s r

theorem complement_length (P : Profile) : (complement P).length = 2 * P.length := by
  exact TripletMax.complement_length P

theorem complement_usedTaxa (P : Profile) : usedTaxa (complement P) = usedTaxa P := by
  exact TripletMax.complement_usedTaxa P

theorem complement_taxa_predicate (P : Profile) (F : Triple → Prop) :
    (∀ q ∈ complement P, F q.taxa) ↔ ∀ q ∈ P, F q.taxa := by
  exact TripletMax.complement_taxa_predicate P F

theorem common_taxon_preserved (P : Profile) (x : ℕ) :
    (∀ q ∈ complement P, x ∈ q.taxa.labels) ↔ ∀ q ∈ P, x ∈ q.taxa.labels := by
  exact TripletMax.common_taxon_preserved P x

theorem complement_block_count (P : Profile) (q : Triple) :
    ((complement P).map Query.taxa).count q = 2 * (P.map Query.taxa).count q := by
  exact TripletMax.complement_block_count P q

theorem complement_dup_score (t : Tree) (P : Profile)
    (ht : WellFormed t) (hP : Present t P) :
    dupTotal t (complement P) = P.length + agreement t P := by
  exact TripletMax.complement_dup_score t P ht hP

theorem complement_rf_score (t : Tree) (P : Profile)
    (ht : WellFormed t) (hP : Present t P) :
    rfTotal t (complement P) = 2 * (P.length + agreement t P) := by
  exact TripletMax.complement_rf_score t P ht hP

theorem genes_union (P : Profile) : species (genes P) = usedTaxa P := by
  exact TripletMax.genes_union P

theorem direct_dup (P : Profile) (t : Tree) (h : Feasible P t) :
    total .D t (genes (complement P)) = P.length + agreement t P := by
  exact TripletMax.direct_dup P t h

theorem minus_score (c : Goal) (P : Profile) (t : Tree) (h : Feasible P t) :
    minusTotal c t (complement P) = tripThreshold c P.length (agreement t P) := by
  exact TripletMax.minus_score c P t h

theorem dup_decision_reduction (P : Profile) (k : ℕ) :
    (∃ t, Feasible (complement P) t ∧ P.length + k ≤ dupTotal t (complement P)) ↔
    (∃ t, Feasible P t ∧ k ≤ agreement t P) := by
  exact TripletMax.dup_decision_reduction P k

theorem rf_decision_reduction (P : Profile) (k : ℕ) :
    (∃ t, Feasible (complement P) t ∧ 2 * (P.length + k) ≤ rfTotal t (complement P)) ↔
    (∃ t, Feasible P t ∧ k ≤ agreement t P) := by
  exact TripletMax.rf_decision_reduction P k

theorem restricted_dup_decision_reduction (P : Profile) (k : ℕ) (K : Tree → Prop) :
    (∃ t, Feasible (complement P) t ∧ K t ∧ P.length + k ≤ dupTotal t (complement P)) ↔
    (∃ t, Feasible P t ∧ K t ∧ k ≤ agreement t P) := by
  exact TripletMax.restricted_dup_decision_reduction P k K

theorem restricted_rf_decision_reduction (P : Profile) (k : ℕ) (K : Tree → Prop) :
    (∃ t, Feasible (complement P) t ∧ K t ∧ 2 * (P.length + k) ≤ rfTotal t (complement P)) ↔
    (∃ t, Feasible P t ∧ K t ∧ k ≤ agreement t P) := by
  exact TripletMax.restricted_rf_decision_reduction P k K

theorem minus_decision (c : Goal) (P : Profile) (k : ℕ) (K : Tree → Prop) :
    (∃ t, Feasible (complement P) t ∧ K t ∧
      tripThreshold c P.length k ≤ minusTotal c t (complement P)) ↔
    (∃ t, Feasible P t ∧ K t ∧ k ≤ agreement t P) := by
  exact TripletMax.minus_decision c P k K

theorem dup_order_iff (P : Profile) (s t : Tree)
    (hs : Feasible P s) (ht : Feasible P t) :
    dupTotal s (complement P) ≤ dupTotal t (complement P) ↔
      agreement s P ≤ agreement t P := by
  exact TripletMax.dup_order_iff P s t hs ht

theorem exact_dup_gap (P : Profile) (s t : Tree)
    (hs : Feasible P s) (ht : Feasible P t) :
    dupTotal s (complement P) - dupTotal t (complement P) =
      agreement s P - agreement t P := by
  exact TripletMax.exact_dup_gap P s t hs ht

theorem combined_score (t : Tree) (P : Profile) (a b : ℕ) (h : Feasible P t) :
    a * dupTotal t (complement P) + b * rfTotal t (complement P) =
      (a + 2 * b) * (P.length + agreement t P) := by
  exact TripletMax.combined_score t P a b h

theorem combined_order_iff (P : Profile) (s t : Tree) (a b : ℕ)
    (hc : 0 < a + 2 * b) (hs : Feasible P s) (ht : Feasible P t) :
    a * dupTotal s (complement P) + b * rfTotal s (complement P) ≤
      a * dupTotal t (complement P) + b * rfTotal t (complement P) ↔
      agreement s P ≤ agreement t P := by
  exact TripletMax.combined_order_iff P s t a b hc hs ht

theorem mixed_minus (weights : List (Goal × ℕ)) (P : Profile) (t : Tree)
    (ht : Feasible P t) :
    (weights.map (fun p => p.2 * minusTotal p.1 t (complement P))).sum =
      (weights.map (fun p => p.2 * tripThreshold p.1 P.length 0)).sum +
      (weights.map (fun p => p.2 * slope p.1)).sum * agreement t P := by
  exact TripletMax.mixed_minus weights P t ht

theorem l_reduction_bounds_general (m C c d : ℕ) (hbound : m ≤ d * C) :
    m + C ≤ (d + 1) * C ∧ (m + C) - (m + c) = C - c := by
  exact TripletMax.l_reduction_bounds_general m C c d hbound

theorem approximation_transfer_general (m C c ε d : ℚ)
    (hε : 0 ≤ ε) (hbound : m ≤ d * C)
    (happrox : (1 - ε) * (m + C) ≤ m + c) :
    (1 - (d + 1) * ε) * C ≤ c := by
  exact TripletMax.approximation_transfer_general m C c ε d hε hbound happrox

theorem l_reduction_bounds (m C c : ℕ) (hthird : m ≤ 3 * C) :
    m + C ≤ 4 * C ∧ (m + C) - (m + c) = C - c := by
  exact TripletMax.l_reduction_bounds m C c hthird

theorem approximation_transfer (m C c ε : ℚ)
    (hε : 0 ≤ ε) (hthird : m ≤ 3 * C)
    (happrox : (1 - ε) * (m + C) ≤ m + c) :
    (1 - 4 * ε) * C ≤ c := by
  exact TripletMax.approximation_transfer m C c ε hε hthird happrox

theorem minus_scaled (c : Goal) (m C d : ℕ) (h : m ≤ d * C) :
    tripThreshold c m C ≤ (2 * d * baseCost c + slope c * (d+1)) * C := by
  exact TripletMax.minus_scaled c m C d h

theorem minus_gap (c : Goal) (m C z : ℕ) :
    tripThreshold c m C - tripThreshold c m z = slope c * (C-z) := by
  exact TripletMax.minus_gap c m C z

theorem affine_error (m C c ε d a s : ℚ) (hε : 0 ≤ ε) (ha : 0 ≤ a) (hs : 0 ≤ s)
    (hbound : m ≤ d * C)
    (happrox : (1 - ε) * (2*m*a + s*(m+C)) ≤ 2*m*a + s*(m+c)) :
    (s - (2*d*a + s*(d+1))*ε)*C ≤ s*c := by
  exact TripletMax.affine_error m C c ε d a s hε ha hs hbound happrox

theorem cut_identity {t : Tree} {E : Edges}
    (b : ℕ) (ht : WellFormed t) (h : GraphOn (leaves t) E) :
    utility 1 b t (pairs E) = 2 * E.length + price (cut E) t := by
  exact TripletMax.cut_identity b ht h

theorem input_union {V : Clade} {E : Edges}
    (g : GraphOn V E) :
    species (withTaxa (host V E) E) = host V E := by
  exact TripletMax.input_union g

theorem cut_threshold {V : Clade} {E : Edges}
    (g : GraphOn V E) (c : Goal) (hc : MainCost c)
    (k : ℕ) (pos : 0 < k) (cap : k ≤ E.length) :
    let P := withTaxa (host V E) E
    (∃ t, On (species P) t ∧ width V E * k ≤ total c t P + debit c P) ↔
      CutAtLeast V E k := by
  exact TripletMax.cut_threshold g c hc k pos cap

theorem complete_coal {t g : Tree} {X : Clade}
    (ht : On X t) (hg : On X g) :
    coalescence t g + price (depth t) g = depthSum t := by
  exact TripletMax.complete_coal ht hg

theorem branch_bound {t : Tree} {X : Clade} {e : ℕ × ℕ} {z : ℕ}
    (a : Tagged X e z) (ht : On X t) :
    duplications t (branchGene X e z) ≤ X.card - 3 + topPair t e ∧
    coalescence t (branchGene X e z) + depth t {e.1,e.2} ≤ depthSum t := by
  exact TripletMax.branch_bound a ht

theorem branch_equal {t : Tree} {X : Clade} {e : ℕ × ℕ} {z : ℕ}
    (a : Tagged X e z) (ht : On X t)
    (h : lca t (leaves (wedge e z)) = []) :
    duplications t (branchGene X e z) = X.card - 3 + topPair t e ∧
    coalescence t (branchGene X e z) + depth t {e.1,e.2} = depthSum t := by
  exact TripletMax.branch_equal a ht h

theorem pair_bound {t : Tree} {X : Clade}
    (ht : On X t) (u v : ℕ) (hu : u ∈ X) (hv : v ∈ X) (ne : u ≠ v) :
    duplications t (pairGene X u v) ≤ X.card - 2 ∧
    coalescence t (pairGene X u v) + depth t {u,v} ≤ depthSum t := by
  exact TripletMax.pair_bound ht u v hu hv ne

theorem pair_equal {t : Tree} {X : Clade}
    (ht : On X t) (u v : ℕ) (hu : u ∈ X) (hv : v ∈ X) (ne : u ≠ v)
    (root : depth t {u,v} = 0) :
    duplications t (pairGene X u v) = X.card - 2 ∧
    coalescence t (pairGene X u v) = depthSum t := by
  exact TripletMax.pair_equal ht u v hu hv ne root

theorem duplicate_combs (V : Clade) (E : Edges) (g : GraphOn V E) (non : E ≠ []) :
    CombFamily (universeOf V E) (dupInput V E) := by
  exact TripletMax.duplicate_combs V E g non

theorem complete_dup_decision (V : Clade) (E : Edges) (g : GraphOn V E)
    (non : E ≠ []) (k : ℕ) :
    (∃ t, On (universeOf V E) t ∧
      E.length * ((universeOf V E).card - 3) + k ≤ total .D t (dupInput V E)) ↔
      CutAtLeast V E k := by
  exact TripletMax.complete_dup_decision V E g non k

theorem depth_order {t : Tree}
    (ht : WellFormed t) :
    depthSum t ≤ peak (leaves t).card ∧
    (depthSum t = peak (leaves t).card → ∃ L, OrderModel t L) := by
  exact TripletMax.depth_order ht

theorem optimal_comb {t : Tree}
    (ht : WellFormed t) :
    depthSum t = peak (leaves t).card ↔ Caterpillar t := by
  exact TripletMax.optimal_comb ht

theorem order_exists {X : Clade} {L : List ℕ}
    (h : orderOn X L) (non : X.Nonempty) :
    ∃ t, On X t ∧ depthSum t = peak X.card ∧ OrderModel t L := by
  exact TripletMax.order_exists h non

theorem anchored_half (P : Profile) (z : ℕ) (live : z ∈ usedTaxa P)
    (h : ∀ u ∈ P, z ∈ cherry u.taxa u.resolution) :
    ∃ t, Feasible P t ∧ Caterpillar t ∧ P.length ≤ 2 * agreement t P := by
  exact TripletMax.anchored_half P z live h

theorem require_order {t : Tree} {V : Clade} {z : ℕ} {E : Edges} {x y : ℕ}
    (s : z ∉ V) (a : x ∈ V) (d : y ∈ V) (neq : x ≠ y)
    (ht : On (insert z V) t) (g : GraphOn V E) (b k : ℕ)
    (cap : k ≤ E.length*(insert z V).card)
    (pass : benchmark E.length (insert z V).card b ≤
      utility 1 b t (guarded (insert z V) E z x y b) + k) :
    depthSum t = peak (insert z V).card ∧ ∃ L, orderOn V L ∧ OrderModel t (z::L) := by
  exact TripletMax.require_order s a d neq ht g b k cap pass

theorem fixed_profile {t : Tree} {V : Clade} {z : ℕ} {E : Edges} {L : List ℕ} {x y : ℕ}
    (s : z ∉ V) (a : x ∈ V) (d : y ∈ V) (g : GraphOn V E)
    (ht : On (insert z V) t) (m : OrderModel t (z::L))
    (eq : depthSum t = peak (insert z V).card) (b : ℕ) :
    utility 1 b t (guarded (insert z V) E z x y b) + sumPosition E L =
      benchmark E.length (insert z V).card b := by
  exact TripletMax.fixed_profile s a d g ht m eq b

theorem guarded_combs {V : Clade} {z : ℕ} {E : Edges} {x y : ℕ}
    (s : z ∉ V) (a : x ∈ V) (d : y ∈ V) (g : GraphOn V E)
    (b : ℕ) : CombFamily (insert z V) (guarded (insert z V) E z x y b) := by
  exact TripletMax.guarded_combs s a d g b

theorem complete_decision (V : Clade) (E : Edges) (z x y : ℕ)
    (s : z ∉ V) (a : x ∈ V) (d : y ∈ V) (neq : x ≠ y) (g : GraphOn V E)
    (c : Goal) (hc : MainCost c) (k : ℕ) (cap : k ≤ E.length*(insert z V).card) :
    let X := insert z V
    let b := dupWeight c
    let P := guarded X E z x y b
    (∃ t, On X t ∧ benchmark E.length X.card b ≤ total c t P + debit c P + k) ↔
      EarlyCover V E k := by
  exact TripletMax.complete_decision V E z x y s a d neq g c hc k cap

theorem comb_decision (V : Clade) (E : Edges) (z x y : ℕ)
    (s : z ∉ V) (a : x ∈ V) (d : y ∈ V) (neq : x ≠ y) (g : GraphOn V E)
    (c : Goal) (hc : MainCost c) (k : ℕ) (cap : k ≤ E.length*(insert z V).card) :
    let X := insert z V
    let b := dupWeight c
    let P := guarded X E z x y b
    (∃ t, On X t ∧ Caterpillar t ∧ benchmark E.length X.card b ≤
      total c t P + debit c P + k) ↔ EarlyCover V E k := by
  exact TripletMax.comb_decision V E z x y s a d neq g c hc k cap

theorem full_rf_price (X : Clade) (P : Family) (t : Tree)
    (ht : On X t) (h : ∀ g ∈ P, On X g) :
    sumRF t P + 2 * price (freq P) t = 2 * P.length * (X.card - 1) := by
  exact TripletMax.full_rf_price X P t ht h

theorem path_partition {w : Price} {H : Finset Clade}
    (p : Priced w H) (A B : Clade) (ab : A ⊆ B) :
    ways A B = safe w A B + ∑ C ∈ between H A B, ways A C * safe w C B := by
  exact TripletMax.path_partition p A B ab

theorem clear_count {w : Price} {H : Finset Clade} {A B : Clade}
    (p : Priced w H) (ab : A ⊆ B) :
    clearRun H A B = safe w A B := by
  exact TripletMax.clear_count p ab

theorem state_bound (X : Clade) (H : Finset Clade) :
    (states X H).card ≤ 1 + X.card + H.card + 3 * H.card * H.card := by
  exact TripletMax.state_bound X H

theorem costs_exact {w : Price} {H : Finset Clade}
    (p : Priced w H) (X : Clade) :
    ExactTable w X H (states X H) (costs w H (states X H) X.card) := by
  exact TripletMax.costs_exact p X

theorem table_realized {w f : Price} {H V : Finset Clade} {X : Clade}
    (p : Priced w H) (tab : ExactTable w X H V f)
    (A : Clade) (key : A ∈ V) (ha : A.Nonempty) (sub : A ⊆ X) :
    ∃ t, On A t ∧ price w t = f A := by
  exact TripletMax.table_realized p tab A key ha sub

theorem split_states {w : Price} {H : Finset Clade} {A B C : Clade}
    (X : Clade) (p : Priced w H)
    (separate : Disjoint B C) (away : Disjoint A (B ∪ C))
    (u : w (A ∪ B) ≠ 0) (v : w (A ∪ C) ≠ 0) :
    A ∪ (B ∪ C) ∈ states X H ∧ A ∈ states X H ∧ B ∪ C ∈ states X H := by
  exact TripletMax.split_states X p separate away u v

theorem anchor_every {w f : Price} {H : Finset Clade} {X : Clade}
    (p : Priced w H) (tab : ExactTable w X H (states X H) f)
    (t : Tree) (ht : WellFormed t) (sub : leaves t ⊆ X) :
    Anchor w (states X H) f t := by
  exact TripletMax.anchor_every p tab t ht sub

theorem sparse_minimum {w : Price} {H : Finset Clade}
    (p : Priced w H) (X : Clade) (h : X.Nonempty) :
    let F := costs w H (states X H) X.card
    (∃ t, On X t ∧ price w t = F X) ∧ ∀ t, On X t → F X ≤ price w t := by
  exact TripletMax.sparse_minimum p X h

theorem maxrf_exact (P : Family) (X : Clade) (h : X.Nonempty) (all : ∀ g ∈ P, On X g) :
    (∃ t, On X t ∧ sumRF t P = bestRF P X) ∧
    ∀ t, On X t → sumRF t P ≤ bestRF P X := by
  exact TripletMax.maxrf_exact P X h all

theorem maxrf_threshold (P : Family) (X : Clade) (h : X.Nonempty)
    (all : ∀ g ∈ P, On X g) (k : ℕ) :
    k ≤ bestRF P X ↔ ∃ t, On X t ∧ k ≤ sumRF t P := by
  exact TripletMax.maxrf_threshold P X h all k

end TripletMaxChallenge
