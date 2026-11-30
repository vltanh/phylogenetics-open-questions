import TripletMax.Main

namespace TripletMaxChallenge
open TripletMax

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

theorem complement_dup_score (t : Tree) (P : Profile)
    (ht : WellFormed t) (hP : Present t P) :
    dupTotal t (complement P) = P.length + agreement t P := by
  exact TripletMax.complement_dup_score t P ht hP

theorem complement_rf_score (t : Tree) (P : Profile)
    (ht : WellFormed t) (hP : Present t P) :
    rfTotal t (complement P) = 2 * (P.length + agreement t P) := by
  exact TripletMax.complement_rf_score t P ht hP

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

theorem complement_block_count (P : Profile) (q : Triple) :
    ((complement P).map Query.taxa).count q = 2 * (P.map Query.taxa).count q := by
  exact TripletMax.complement_block_count P q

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

end TripletMaxChallenge
