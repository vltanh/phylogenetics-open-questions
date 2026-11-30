module

public import BoundedReconstruction.Public

@[expose] public section

namespace BoundedReconstructionChallenge

open BoundedReconstruction

theorem induced_branch_depth {V : Type*} [SemilatticeInf V] [OrderBot V] [Fintype V]
    (T : RootedTree V) (L : Set V) (C : Finset V) {g r : ℝ}
    (hg : 0 ≤ g) (hr : 0 ≤ r) (hd : DepthBound T L g)
    (hcover : Covers T L C r) {u b : V}
    (he : Edge u b) (hc : ∃ c ∈ C, b ≤ c) :
    ∃ c ∈ C, b ≤ c ∧ T.depth c - T.depth u ≤ g + 2 * r := by
  exact BoundedReconstruction.induced_branch_depth T L C hg hr hd hcover he hc

theorem exact_projection_minimum {V : Type*} [SemilatticeInf V] [OrderBot V] [Fintype V]
    (T : RootedTree V) (L : Set V) (C : Finset V) {g r τ : ℝ}
    (hg : 0 ≤ g) (hr : 0 ≤ r) (hd : DepthBound T L g)
    (hcover : Covers T L C r) (hroot : (⊥ : V) ∈ C)
    (hτ : g + 3 * r ≤ τ) {s p : V}
    (hp : Projection C s p) (hs : T.depth s ≤ r) :
    (∃ x ∈ C, boundedOracle T τ s x = some (T.dist s x) ∧
      score T s x = height T s p) ∧
    (∀ x ∈ C, height T s p ≤ score T s x) := by
  exact BoundedReconstruction.exact_projection_minimum T L C hg hr hd hcover hroot hτ hp hs

theorem minimizer_location {V : Type*} [SemilatticeInf V] [OrderBot V]
    (T : RootedTree V) {C : Finset V} {s p x : V}
    (hp : Projection C s p) (hx : x ∈ C)
    (he : score T s x = height T s p) :
    p = s ⊓ x ∧ p ≤ x ∧ T.depth p = T.dist s ⊥ - height T s p := by
  exact BoundedReconstruction.minimizer_location T hp hx he

theorem projection_fiber_bound {V : Type*} [SemilatticeInf V] [OrderBot V]
    (T : RootedTree V) {C : Finset V} {s t p : V} {r : ℝ}
    (hs : Projection C s p) (ht : Projection C t p)
    (hsr : height T s p ≤ r) (htr : height T t p ≤ r) :
    T.dist s t ≤ 2 * r := by
  exact BoundedReconstruction.projection_fiber_bound T hs ht hsr htr

theorem projection_fiber_gluing {V : Type*} [SemilatticeInf V] [OrderBot V]
    (T : RootedTree V) {C : Finset V} {s t p q : V}
    (hs : Projection C s p) (ht : Projection C t q) (hne : p ≠ q) :
    T.dist s t = height T s p + T.dist p q + height T t q := by
  exact BoundedReconstruction.projection_fiber_gluing T hs ht hne

theorem metric_reassembly {V : Type*} [SemilatticeInf V] [OrderBot V]
    (T : RootedTree V) (C : Finset V) (P : V → V) (inside : V → V → ℝ)
    (hp : ∀ s, Projection C s (P s))
    (hi : ∀ s t, P s = P t → inside s t = T.dist s t) :
    ∀ s t, reassembledDistance T P inside s t = T.dist s t := by
  exact BoundedReconstruction.metric_reassembly T C P inside hp hi

theorem admissible_thresholds {ε τ g : ℝ} (hε : 0 < ε) (hτ : 0 < τ)
    (hg : 0 ≤ g) (hgap : (2 + ε) * g ≤ τ) :
    0 < radius ε τ ∧ radius ε τ < τ ∧
    2 * (g + 2 * radius ε τ) ≤ τ ∧
    g + 3 * radius ε τ ≤ τ ∧ 2 * radius ε τ ≤ τ := by
  exact BoundedReconstruction.admissible_thresholds hε hτ hg hgap

theorem query_work_bound {n m W r L : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m)
    (hmn : m ≤ n) (hcount : m ≤ 2 + 2 * W / r) :
    2 * n * m + m * m + 2 * n * L ≤
      6 * n + 6 * n * W / r + 2 * n * L := by
  exact BoundedReconstruction.query_work_bound hn hm hmn hcount

theorem quartet_observation_equality (h : ℕ) (q q' : LowerBound.Quartet) (τ : ℝ)
    (hτ : τ < 2 * (h : ℝ) + 2) :
    LowerBound.quartetOracle h q τ = LowerBound.quartetOracle h q' τ := by
  exact BoundedReconstruction.quartet_observation_equality h q q' τ hτ

theorem no_recovery_below_cutoff (h : ℕ) (τ : ℝ)
    (hτ : τ < 2 * (h : ℝ) + 2)
    (recover : (LowerBound.BlobLeaf h → LowerBound.BlobLeaf h → Option ℝ) →
      (LowerBound.BlobLeaf h → LowerBound.BlobLeaf h → ℝ)) :
    ¬ (recover (LowerBound.quartetOracle h .q01_23 τ) =
        LowerBound.quartetBlobDistance h .q01_23 ∧
      recover (LowerBound.quartetOracle h .q02_13 τ) =
        LowerBound.quartetBlobDistance h .q02_13) := by
  exact BoundedReconstruction.no_recovery_below_cutoff h τ hτ recover

theorem sharp_leading_coefficient (c : ℝ) (hc : c < 2) :
    ∃ H : ℕ, ∀ h : ℕ, H ≤ h →
      LowerBound.quartetOracle h .q01_23 (c * ((h : ℝ) + 2)) =
        LowerBound.quartetOracle h .q02_13 (c * ((h : ℝ) + 2)) ∧
      LowerBound.quartetBlobDistance h .q01_23 ≠
        LowerBound.quartetBlobDistance h .q02_13 := by
  exact BoundedReconstruction.sharp_leading_coefficient c hc

theorem quartet_leaf_number (h : ℕ) :
    Fintype.card (LowerBound.BlobLeaf h) = 4 * 2 ^ h := by
  exact BoundedReconstruction.quartet_leaf_number h

end BoundedReconstructionChallenge
