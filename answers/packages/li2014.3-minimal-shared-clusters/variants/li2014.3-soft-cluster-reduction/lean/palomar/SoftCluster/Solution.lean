import SoftCluster.Main

/-! Source-reviewed solution draft. It has not been compiled or kernel-replayed. -/
noncomputable section
namespace SoftClusterChallenge
open SoftCluster
universe u
variable {α : Type u} [DecidableEq α] [Fintype α]

theorem soft_cluster_iff (H : Finset (Finset α)) (hH : FullHierarchy H)
    (A : Finset α) (hsize : 2 ≤ A.card) :
    Stable H A ↔ SiblingUnion H A := by
  exact SoftCluster.soft_cluster_iff (H := H) (hH := hH) (A := A) (hsize := hsize)

theorem common_soft_cluster_iff (P : Finset (Finset (Finset α)))
    (hP : ∀ H ∈ P, FullHierarchy H) (A : Finset α) (hsize : 2 ≤ A.card) :
    Stable (P.biUnion id) A ↔ ∀ H ∈ P, SiblingUnion H A := by
  exact SoftCluster.common_soft_cluster_iff (P := P) (hP := hP) (A := A) (hsize := hsize)

theorem crossing_forces {A B C : Finset α} (hcross : Crosses A C)
    (hAB : A ⊆ B) (hBC : Compatible B C) : C ⊆ B := by
  exact SoftCluster.crossing_forces (A := A) (B := B) (C := C) (hcross := hcross) (hAB := hAB) (hBC := hBC)

theorem crossing_grows {A C : Finset α} (h : Crosses A C) :
    A.card < (A ∪ C).card := by
  exact SoftCluster.crossing_grows (A := A) (C := C) (h := h)

theorem closureFuel_terminates [Fintype α] (F : Finset (Finset α))
    (k : ℕ) (A : Finset α) (hbudget : Fintype.card α ≤ k + A.card) :
    Stable F (closureFuel F k A) := by
  exact SoftCluster.closureFuel_terminates (F := F) (k := k) (A := A) (hbudget := hbudget)

theorem closure_spec [Fintype α] (F : Finset (Finset α)) (A : Finset α) :
    A ⊆ close F A ∧ Stable F (close F A) ∧
      ∀ B, Stable F B → A ⊆ B → close F A ⊆ B := by
  exact SoftCluster.closure_spec (F := F) (A := A)

theorem terminal_run_unique [Fintype α] (F : Finset (Finset α)) {A B : Finset α}
    (h : Relation.ReflTransGen (Inflate F) A B) (hB : Stable F B) : B = close F A := by
  exact SoftCluster.terminal_run_unique (F := F) (A := A) (B := B) (h := h) (hB := hB)

theorem closure_monotone [Fintype α] (F : Finset (Finset α)) {A B : Finset α}
    (hAB : A ⊆ B) : close F A ⊆ close F B := by
  exact SoftCluster.closure_monotone (F := F) (A := A) (B := B) (hAB := hAB)

theorem closure_idempotent [Fintype α] (F : Finset (Finset α)) (A : Finset α) :
    close F (close F A) = close F A := by
  exact SoftCluster.closure_idempotent (F := F) (A := A)

theorem pair_candidate_spec [Fintype α] (F : Finset (Finset α)) {A : Finset α}
    (hA : PairCandidate F A) : Stable F A ∧ 2 ≤ A.card := by
  exact SoftCluster.pair_candidate_spec (F := F) (A := A) (hA := hA)

theorem minimal_is_pair_closure [Fintype α] (F : Finset (Finset α)) {A : Finset α}
    (hA : MinimalNontrivial F A) {a b : α} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    A = close F {a,b} := by
  exact SoftCluster.minimal_is_pair_closure (F := F) (A := A) (hA := hA) (a := a) (b := b) (ha := ha) (hb := hb) (hab := hab)

theorem minimal_candidates_exact [Fintype α] (F : Finset (Finset α)) (A : Finset α) :
    MinimalNontrivial F A ↔
      PairCandidate F A ∧ ∀ B, PairCandidate F B → B ⊆ A → B = A := by
  exact SoftCluster.minimal_candidates_exact (F := F) (A := A)

theorem minimum_candidates_exact [Fintype α] (F : Finset (Finset α)) {A : Finset α}
    (hA : PairCandidate F A)
    (hmin : ∀ B, PairCandidate F B → A.card ≤ B.card) : MinimumNontrivial F A := by
  exact SoftCluster.minimum_candidates_exact (F := F) (A := A) (hA := hA) (hmin := hmin)

theorem stable_inter {F : Finset (Finset α)} {A B : Finset α}
    (hA : Stable F A) (hB : Stable F B) : Stable F (A ∩ B) := by
  exact SoftCluster.stable_inter (F := F) (A := A) (B := B) (hA := hA) (hB := hB)

theorem stable_sdiff_of_crossing {F : Finset (Finset α)} {A B : Finset α}
    (hA : Stable F A) (hB : Stable F B) (hcross : Crosses A B) :
    Stable F (A \ B) := by
  exact SoftCluster.stable_sdiff_of_crossing (F := F) (A := A) (B := B) (hA := hA) (hB := hB) (hcross := hcross)

theorem minimal_large_is_strong {F : Finset (Finset α)} {A B : Finset α}
    (hA : MinimalNontrivial F A) (hcard : 3 ≤ A.card) (hB : Stable F B) :
    Compatible A B := by
  exact SoftCluster.minimal_large_is_strong (F := F) (A := A) (B := B) (hA := hA) (hcard := hcard) (hB := hB)

theorem pair_exchange {F H : Finset (Finset α)} (hH : Admissible F H)
    {a b : α} (hab : a ≠ b) (hp : Stable F {a, b}) :
    Admissible F (movedHierarchy a b H) ∧
      {a, b} ∈ movedHierarchy a b H ∧ H.card ≤ (movedHierarchy a b H).card := by
  exact SoftCluster.pair_exchange (F := F) (H := H) (hH := hH) (a := a) (b := b) (hab := hab) (hp := hp)

theorem minimal_exchange (F H : Finset (Finset α)) (hH : Admissible F H)
    (A : Finset α) (hA : MinimalNontrivial F A) :
    ∃ K, Admissible F K ∧ A ∈ K ∧ H.card ≤ K.card := by
  exact SoftCluster.minimal_exchange (F := F) (H := H) (hH := hH) (A := A) (hA := hA)

theorem maximum_contains_minimal (F H : Finset (Finset α))
    (hH : MaximumHierarchy F H) (A : Finset α) (hA : MinimalNontrivial F A) :
    ∃ K, MaximumHierarchy F K ∧ A ∈ K ∧ K.card = H.card := by
  exact SoftCluster.maximum_contains_minimal (F := F) (H := H) (hH := hH) (A := A) (hA := hA)

theorem stable_quotient_iff (F : Finset (Finset α)) (A : Finset α)
    (hA : A.Nonempty) (hstable : Stable F A) (B : Finset (Quotient A)) :
    Stable (quotientFamily A F) B ↔ Stable F (pull A B) := by
  exact SoftCluster.stable_quotient_iff (F := F) (A := A) (hA := hA) (hstable := hstable) (B := B)

theorem contracted_input_hierarchy (H : Finset (Finset α)) (hH : FullHierarchy H)
    (hempty : ∅ ∉ H) (A : Finset α) (hA : A.Nonempty) (hstable : Stable H A) :
    FullHierarchy (projectHierarchy A H) ∧ ∅ ∉ projectHierarchy A H := by
  exact SoftCluster.contracted_input_hierarchy (H := H) (hH := hH) (hempty := hempty) (A := A) (hA := hA) (hstable := hstable)

theorem quotient_admissible (F H : Finset (Finset α)) (hH : Admissible F H)
    (A : Finset α) (hA : MinimalNontrivial F A) (hmem : A ∈ H) :
    Admissible (quotientFamily A F) (projectHierarchy A H) ∧
      H.card = (projectHierarchy A H).card + A.card := by
  exact SoftCluster.quotient_admissible (F := F) (H := H) (hH := hH) (A := A) (hA := hA) (hmem := hmem)

theorem lift_admissible (F : Finset (Finset α)) (A : Finset α)
    (hA : MinimalNontrivial F A) (H : Finset (Finset (Quotient A)))
    (hH : Admissible (quotientFamily A F) H) :
    Admissible F (liftHierarchy A H) ∧ A ∈ liftHierarchy A H ∧
      (liftHierarchy A H).card = H.card + A.card := by
  exact SoftCluster.lift_admissible (F := F) (A := A) (hA := hA) (H := H) (hH := hH)

theorem quotient_card (A : Finset α) :
    Fintype.card (Quotient A) + A.card = Fintype.card α + 1 := by
  exact SoftCluster.quotient_card (A := A)

theorem quotient_card_lt (A : Finset α) (hA : 2 ≤ A.card) :
    Fintype.card (Quotient A) < Fintype.card α := by
  exact SoftCluster.quotient_card_lt (A := A) (hA := hA)

theorem lift_project_eq (F H : Finset (Finset α)) (hH : Admissible F H)
    (A : Finset α) (hA : MinimalNontrivial F A) (hmem : A ∈ H) :
    liftHierarchy A (projectHierarchy A H) = H := by
  exact SoftCluster.lift_project_eq (F := F) (H := H) (hH := hH) (A := A) (hA := hA) (hmem := hmem)

theorem greedy_run_exists [Nonempty α] (F : Finset (Finset α)) :
    ∃ k, GreedyRun F k := by
  exact SoftCluster.greedy_run_exists (F := F)

theorem greedy_run_optimal {F : Finset (Finset α)} {k : ℕ}
    (run : GreedyRun F k) :
    ∃ H, MaximumHierarchy F H ∧ H.card = Fintype.card α + k := by
  exact SoftCluster.greedy_run_optimal (F := F) (k := k) (run := run)

theorem greedy_lengths_equal {F : Finset (Finset α)} {k l : ℕ}
    (first : GreedyRun F k) (second : GreedyRun F l) : k = l := by
  exact SoftCluster.greedy_lengths_equal (F := F) (k := k) (l := l) (first := first) (second := second)

end SoftClusterChallenge
