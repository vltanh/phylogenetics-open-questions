module

public import SoftCluster.Defs
public import SoftCluster.ExchangeDefs
public import SoftCluster.GreedyDefs
public import SoftCluster.PairDefs
public import SoftCluster.QuotientDefs
public import SoftCluster.RunDefs
public import SoftCluster.SinkRunDefs

@[expose] public section

namespace SoftClusterChallenge
open SoftCluster
universe u

theorem soft_cluster_iff {α : Type u} [DecidableEq α] [Fintype α] (H : Finset (Finset α))
    (hH : FullHierarchy H)
    (A : Finset α) (hsize : 2 ≤ A.card) :
    Stable H A ↔ SiblingUnion H A := by
  sorry

theorem common_soft_cluster_iff {α : Type u} [DecidableEq α] [Fintype α] (P : Finset (Finset (Finset α)))
    (hP : ∀ H ∈ P, FullHierarchy H) (A : Finset α) (hsize : 2 ≤ A.card) :
    Stable (P.biUnion id) A ↔ ∀ H ∈ P, SiblingUnion H A := by
  sorry

theorem crossing_forces {α : Type u} [DecidableEq α] [Fintype α] {A B C : Finset α} (hcross : Crosses A C)
    (hAB : A ⊆ B) (hBC : Compatible B C) : C ⊆ B := by
  sorry

theorem crossing_grows {α : Type u} [DecidableEq α] [Fintype α] {A C : Finset α} (h : Crosses A C) :
    A.card < (A ∪ C).card := by
  sorry

set_option linter.overlappingInstances false in
theorem closureFuel_terminates {α : Type u} [DecidableEq α] [Fintype α] [Fintype α]
    (F : Finset (Finset α))
    (k : ℕ) (A : Finset α) (hbudget : Fintype.card α ≤ k + A.card) :
    Stable F (closureFuel F k A) := by
  sorry

set_option linter.overlappingInstances false in
theorem closure_spec {α : Type u} [DecidableEq α] [Fintype α] [Fintype α] (F : Finset (Finset α))
    (A : Finset α) :
    A ⊆ close F A ∧ Stable F (close F A) ∧
      ∀ B, Stable F B → A ⊆ B → close F A ⊆ B := by
  sorry

set_option linter.overlappingInstances false in
theorem terminal_run_unique {α : Type u} [DecidableEq α] [Fintype α] [Fintype α] (F : Finset (Finset α))
    {A B : Finset α}
    (h : Relation.ReflTransGen (Inflate F) A B) (hB : Stable F B) : B = close F A := by
  sorry

set_option linter.overlappingInstances false in
theorem closure_monotone {α : Type u} [DecidableEq α] [Fintype α] [Fintype α] (F : Finset (Finset α))
    {A B : Finset α}
    (hAB : A ⊆ B) : close F A ⊆ close F B := by
  sorry

set_option linter.overlappingInstances false in
theorem closure_idempotent {α : Type u} [DecidableEq α] [Fintype α] [Fintype α] (F : Finset (Finset α))
    (A : Finset α) :
    close F (close F A) = close F A := by
  sorry

set_option linter.overlappingInstances false in
theorem pair_candidate_spec {α : Type u} [DecidableEq α] [Fintype α] [Fintype α] (F : Finset (Finset α))
    {A : Finset α}
    (hA : PairCandidate F A) : Stable F A ∧ 2 ≤ A.card := by
  sorry

set_option linter.overlappingInstances false in
theorem minimal_is_pair_closure {α : Type u} [DecidableEq α] [Fintype α] [Fintype α]
    (F : Finset (Finset α)) {A : Finset α}
    (hA : MinimalNontrivial F A) {a b : α} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    A = close F {a,b} := by
  sorry

set_option linter.overlappingInstances false in
theorem minimal_candidates_exact {α : Type u} [DecidableEq α] [Fintype α] [Fintype α]
    (F : Finset (Finset α)) (A : Finset α) :
    MinimalNontrivial F A ↔
      PairCandidate F A ∧ ∀ B, PairCandidate F B → B ⊆ A → B = A := by
  sorry

set_option linter.overlappingInstances false in
theorem minimum_candidates_exact {α : Type u} [DecidableEq α] [Fintype α] [Fintype α]
    (F : Finset (Finset α)) {A : Finset α}
    (hA : PairCandidate F A)
    (hmin : ∀ B, PairCandidate F B → A.card ≤ B.card) : MinimumNontrivial F A := by
  sorry

theorem stable_inter {α : Type u} [DecidableEq α] [Fintype α] {F : Finset (Finset α)} {A B : Finset α}
    (hA : Stable F A) (hB : Stable F B) : Stable F (A ∩ B) := by
  sorry

theorem stable_sdiff_of_crossing {α : Type u} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
    {A B : Finset α}
    (hA : Stable F A) (hB : Stable F B) (hcross : Crosses A B) :
    Stable F (A \ B) := by
  sorry

theorem minimal_large_is_strong {α : Type u} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
    {A B : Finset α}
    (hA : MinimalNontrivial F A) (hcard : 3 ≤ A.card) (hB : Stable F B) :
    Compatible A B := by
  sorry

theorem pair_exchange {α : Type u} [DecidableEq α] [Fintype α] {F H : Finset (Finset α)}
    (hH : Admissible F H)
    {a b : α} (hab : a ≠ b) (hp : Stable F {a, b}) :
    Admissible F (movedHierarchy a b H) ∧
      {a, b} ∈ movedHierarchy a b H ∧ H.card ≤ (movedHierarchy a b H).card := by
  sorry

theorem minimal_exchange {α : Type u} [DecidableEq α] [Fintype α] (F H : Finset (Finset α))
    (hH : Admissible F H)
    (A : Finset α) (hA : MinimalNontrivial F A) :
    ∃ K, Admissible F K ∧ A ∈ K ∧ H.card ≤ K.card := by
  sorry

theorem maximum_contains_minimal {α : Type u} [DecidableEq α] [Fintype α] (F H : Finset (Finset α))
    (hH : MaximumHierarchy F H) (A : Finset α) (hA : MinimalNontrivial F A) :
    ∃ K, MaximumHierarchy F K ∧ A ∈ K ∧ K.card = H.card := by
  sorry

theorem stable_quotient_iff {α : Type u} [DecidableEq α] [Fintype α] (F : Finset (Finset α))
    (A : Finset α)
    (hA : A.Nonempty) (hstable : Stable F A) (B : Finset (Quotient A)) :
    Stable (quotientFamily A F) B ↔ Stable F (pull A B) := by
  sorry

theorem contracted_input_hierarchy {α : Type u} [DecidableEq α] [Fintype α] (H : Finset (Finset α))
    (hH : FullHierarchy H)
    (hempty : ∅ ∉ H) (A : Finset α) (hA : A.Nonempty) (hstable : Stable H A) :
    FullHierarchy (projectHierarchy A H) ∧ ∅ ∉ projectHierarchy A H := by
  sorry

theorem quotient_admissible {α : Type u} [DecidableEq α] [Fintype α] (F H : Finset (Finset α))
    (hH : Admissible F H)
    (A : Finset α) (hA : MinimalNontrivial F A) (hmem : A ∈ H) :
    Admissible (quotientFamily A F) (projectHierarchy A H) ∧
      H.card = (projectHierarchy A H).card + A.card := by
  sorry

theorem lift_admissible {α : Type u} [DecidableEq α] [Fintype α] (F : Finset (Finset α)) (A : Finset α)
    (hA : MinimalNontrivial F A) (H : Finset (Finset (Quotient A)))
    (hH : Admissible (quotientFamily A F) H) :
    Admissible F (liftHierarchy A H) ∧ A ∈ liftHierarchy A H ∧
      (liftHierarchy A H).card = H.card + A.card := by
  sorry

theorem quotient_card {α : Type u} [DecidableEq α] [Fintype α] (A : Finset α) :
    Fintype.card (Quotient A) + A.card = Fintype.card α + 1 := by
  sorry

theorem quotient_card_lt {α : Type u} [DecidableEq α] [Fintype α] (A : Finset α) (hA : 2 ≤ A.card) :
    Fintype.card (Quotient A) < Fintype.card α := by
  sorry

theorem lift_project_eq {α : Type u} [DecidableEq α] [Fintype α] (F H : Finset (Finset α))
    (hH : Admissible F H)
    (A : Finset α) (hA : MinimalNontrivial F A) (hmem : A ∈ H) :
    liftHierarchy A (projectHierarchy A H) = H := by
  sorry

theorem greedy_run_exists {α : Type u} [DecidableEq α] [Fintype α] [Nonempty α] (F : Finset (Finset α)) :
    ∃ k, GreedyRun F k := by
  sorry

theorem greedy_run_optimal {α : Type u} [DecidableEq α] [Fintype α] {F : Finset (Finset α)} {k : ℕ}
    (run : GreedyRun F k) :
    ∃ H, MaximumHierarchy F H ∧ H.card = Fintype.card α + k := by
  sorry

theorem greedy_lengths_equal {α : Type u} [DecidableEq α] [Fintype α] {F : Finset (Finset α)} {k l : ℕ}
    (first : GreedyRun F k) (second : GreedyRun F l) : k = l := by
  sorry

theorem legal_zero {α : Type u} [DecidableEq α] [Fintype α] {F : Finset (Finset α)} {k : ℕ} :
    LegalRun F k 0 ↔ GreedyRun F k := by
  sorry

theorem lift_legal {α : Type u} [DecidableEq α] [Fintype α] (F : Finset (Finset α)) (A : Finset α)
    (hA : Stable F A) (size : 2 ≤ A.card) (H : Finset (Finset (Quotient A)))
    (hH : Admissible (quotientFamily A F) H) :
    Admissible F (liftHierarchy A H) ∧ A ∈ liftHierarchy A H ∧
      (liftHierarchy A H).card = H.card + A.card := by
  sorry

theorem skipped_lift {α : Type u} [DecidableEq α] [Fintype α] (F : Finset (Finset α)) (A : Finset α)
    (hA : Stable F A) (size : 2 ≤ A.card) (skip : ¬ MinimalNontrivial F A)
    (H : Finset (Finset (Quotient A))) (hH : Admissible (quotientFamily A F) H) :
    ∃ K, Admissible F K ∧ K.card = H.card + A.card + 1 := by
  sorry

theorem legal_run_hierarchy {α : Type u} [DecidableEq α] [Fintype α] {F : Finset (Finset α)} {k d : ℕ}
    (run : LegalRun F k d) :
    ∃ H, Admissible F H ∧ H.card = Fintype.card α + k + d := by
  sorry

theorem legal_run_deficit {α : Type u} [DecidableEq α] [Fintype α] {F : Finset (Finset α)} {k d g : ℕ}
    (run : LegalRun F k d) (greedy : GreedyRun F g) :
    k + d ≤ g ∧ (k = g ↔ d = 0) := by
  sorry

theorem top_side_exists {α : Type u} [Fintype α] (H : Finset (Finset α)) (hH : FullHierarchy H)
    {a b : α} (hab : a ≠ b) : ∃ C, TopSide H a b C := by
  sorry

theorem top_side_arc {α : Type u} [DecidableEq α] (H : Finset (Finset α)) {a b : α} {C D : Finset α}
    (hc : TopSide H a b C) (hd : TopSide H b a D) (r : α × α) :
    Arc H (a,b) r ↔ seed r ⊆ insert b C ∨ seed r ⊆ insert a D := by
  sorry

theorem reach_iff {α : Type u} [DecidableEq α] [Fintype α] (F : Finset (Finset α)) (p r : α × α) :
    Reach F p r ↔ seed r ⊆ close F (seed p) := by
  sorry

theorem reach_closure {α : Type u} [DecidableEq α] [Fintype α] (F : Finset (Finset α)) (p r : α × α) :
    Reach F p r ↔ close F (seed r) ⊆ close F (seed p) := by
  sorry

theorem image_stable {α β : Type*} [Fintype α] [DecidableEq β] {F : Finset (Finset α)} {f : α → β}
    (hf : Partition F f)
    {A : Finset α} (ha : Stable F A) : Stable (relabel f F) (A.image f) := by
  sorry

theorem inverse_stable {α β : Type*} [Fintype α] [DecidableEq β] {F : Finset (Finset α)} {f : α → β}
    (hf : Partition F f)
    {B : Finset β} (hb : Stable (relabel f F) B) : Stable F (inverse f B) := by
  sorry

theorem partition_step {α β : Type*} [Fintype α] [DecidableEq β] {F : Finset (Finset α)} {f : α → β}
    (hf : Partition F f)
    {A : Finset β} (ha : Stable (relabel f F) A) (hn : A.Nonempty) :
    Partition F (collapse A ∘ f) ∧
      relabel (collapse A ∘ f) F = quotientFamily A (relabel f F) := by
  sorry

theorem partition_id {α : Type u} [DecidableEq α] [Fintype α]
    (F : Finset (Finset α)) : Partition F id ∧ relabel id F = F := by
  sorry

theorem image_close {α β : Type*} [Fintype α] [DecidableEq β] [DecidableEq α] [Fintype β]
    {F : Finset (Finset α)} {f : α → β} (hf : Partition F f)
    (A : Finset α) :
    (close F A).image f = close (relabel f F) (A.image f) := by
  sorry

theorem reach_live {α β : Type*} [Fintype α] [DecidableEq β] [DecidableEq α] {F : Finset (Finset α)}
    {f : α → β} (hf : Partition F f)
    {p r : α × α} (h : Reach F p r) (hr : Live f r) : Live f p := by
  sorry

theorem live_size {α β : Type*} [Fintype α] [DecidableEq β] [DecidableEq α] (F : Finset (Finset α))
    {f : α → β} {p : α × α}
    (hp : Live f p) : 2 ≤ (projected F f p).card := by
  sorry

theorem sink_minimal {α β : Type*} [Fintype α] [DecidableEq β] [DecidableEq α] {F : Finset (Finset α)}
    {f : α → β} (hf : Partition F f)
    {p : α × α} (hp : Sink F f p) : MinimalNontrivial (relabel f F) (projected F f p) := by
  sorry

theorem sink_inside {α β : Type*} [Fintype α] [DecidableEq β] [DecidableEq α] {F : Finset (Finset α)}
    {f : α → β} (hf : Partition F f)
    {B : Finset β} (hb : Stable (relabel f F) B) (size : 2 ≤ B.card) :
    ∃ p, Sink F f p ∧ projected F f p ⊆ B := by
  sorry

theorem sinks_exact {α β : Type*} [Fintype α] [DecidableEq β] [DecidableEq α] {F : Finset (Finset α)}
    {f : α → β} (hf : Partition F f)
    (B : Finset β) :
    MinimalNontrivial (relabel f F) B ↔ ∃ p, Sink F f p ∧ projected F f p = B := by
  sorry

theorem sink_minimum {α β : Type*} [Fintype α] [DecidableEq β] [DecidableEq α] {F : Finset (Finset α)}
    {f : α → β} (hf : Partition F f)
    {p : α × α} (hp : Sink F f p)
    (hmin : ∀ r, Sink F f r → (projected F f p).card ≤ (projected F f r).card) :
    MinimumNontrivial (relabel f F) (projected F f p) := by
  sorry

theorem sink_score {α β : Type*} [Fintype α] [DecidableEq β] [DecidableEq α] [Fintype β]
    {F : Finset (Finset α)} {f : α → β} (hf : Partition F f)
    (size : 2 ≤ Fintype.card β) (cost : Finset β → ℕ) (hc : Monotone cost) :
    ∃ p, Sink F f p ∧ ∀ B, Stable (relabel f F) B → 2 ≤ B.card →
      cost (projected F f p) ≤ cost B := by
  sorry

theorem sink_weight {α β : Type*} [Fintype α] [DecidableEq β] [DecidableEq α] [Fintype β]
    {F : Finset (Finset α)} {f : α → β} (hf : Partition F f)
    (size : 2 ≤ Fintype.card β) (w : β → ℕ) :
    ∃ p, Sink F f p ∧ ∀ B, Stable (relabel f F) B → 2 ≤ B.card →
      ∑ b ∈ projected F f p, w b ≤ ∑ b ∈ B, w b := by
  sorry

theorem sink_endpoints {α β : Type*} [Fintype α] [DecidableEq β] [DecidableEq α] {F : Finset (Finset α)}
    {f : α → β} {p : α × α}
    (hp : Sink F f p) (x : β) :
    x ∈ projected F f p ↔ ∃ r : α × α, Reach F p r ∧ Reach F r p ∧ f r.1 = x := by
  sorry

theorem minimal_size_preserved {β : Type*} [DecidableEq β] {G : Finset (Finset β)} {A B : Finset β}
    (ha : Stable G A) (hs : 2 ≤ A.card) (hb : MinimalNontrivial G B)
    (hl : 2 ≤ (push A B).card) : (push A B).card = B.card := by
  sorry

theorem sink_persists {α β : Type*} [Fintype α] [DecidableEq β] [DecidableEq α] {F : Finset (Finset α)}
    {f : α → β} (hf : Partition F f)
    {p : α × α} (hp : Sink F f p) {A : Finset β}
    (ha : Stable (relabel f F) A) (hs : 2 ≤ A.card)
    (hl : Live (collapse A ∘ f) p) :
    Sink F (collapse A ∘ f) p ∧
      (projected F (collapse A ∘ f) p).card = (projected F f p).card := by
  sorry

theorem sink_run_greedy {α β : Type u} [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β]
    {F : Finset (Finset α)} {f : α → β} {k : ℕ}
    (hf : Partition F f) (run : SinkRun F f k) : GreedyRun (relabel f F) k := by
  sorry

theorem greedy_run_sink {α β : Type u} [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β]
    (F : Finset (Finset α)) {G : Finset (Finset β)} {k : ℕ}
    (run : GreedyRun G k) (f : α → β) (hf : Partition F f) (he : relabel f F = G) :
    SinkRun F f k := by
  sorry

theorem sink_run_iff {α : Type u} [DecidableEq α] [Fintype α] (F : Finset (Finset α)) (k : ℕ) :
    SinkRun F id k ↔ GreedyRun F k := by
  sorry

theorem sink_optimal {α : Type u} [DecidableEq α] [Fintype α] [Nonempty α] (F : Finset (Finset α)) :
    (∃ k, SinkRun F id k) ∧
      ∀ g, SinkRun F id g → ∀ k d, LegalRun F k d → k + d ≤ g ∧ (k = g ↔ d = 0) := by
  sorry

end SoftClusterChallenge
