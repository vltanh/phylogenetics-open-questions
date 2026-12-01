module
public import AllLevelsAPX.Results
public section
namespace AllLevelsAPXChallenge
open Finset
open scoped Classical BigOperators
open AllLevelsAPX

/-- Lemma 1, lifting fixed frame markers and all subdivided generator edges to an original blob. -/
theorem lift_frame (k n : ℕ) (hk : 1 ≤ k) (N : Network) (hN : Valid N n k)
    (f : ℕ → ℕ) (hf : restrictedInjection k n f) (display : realizesFrame k N f) :
    jointPlacement k N f := by
  exact AllLevelsAPX.lift_frame k n hk N hN f hf display

/-- Theorems 3 and 4, distinct unweighted guard and data counts. -/
theorem local_count (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid) (b : Bool) :
    (observations k D b).card = baseline k D b + D.A.length := by
  exact AllLevelsAPX.local_count k hk D ok b

/-- Theorems 3 and 4, additive loss at most one per failed private group. -/
theorem repair (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid) (b : Bool)
    (N : Network) (hN : Valid N (support (observations k D b)).card k) :
    ∃ rank : ℕ → ℕ, Set.InjOn rank (↑(range D.n) : Set ℕ) ∧
      score N (renumbered (observations k D b)) ≤ baseline k D b + forward D rank := by
  exact AllLevelsAPX.repair k hk D ok b N hN

/-- Theorems 3 and 4, every source order attained by a single-blob network. -/
theorem canonical (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid) (b : Bool)
    (rank : ℕ → ℕ) (hr : Set.InjOn rank (↑(range D.n) : Set ℕ)) :
    ∃ N : Network, Valid N (support (observations k D b)).card k ∧ oneBlob N ∧
      score N (renumbered (observations k D b)) = baseline k D b + forward D rank := by
  exact AllLevelsAPX.canonical k hk D ok b rank hr

/-- Theorems 3 and 4, exact optimum for the sparse fixed-level constructions. -/
theorem affine_optimum (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid) (b : Bool) :
    targetOpt k (observations k D b) = baseline k D b + sourceOpt D := by
  exact AllLevelsAPX.affine_optimum k hk D ok b

/-- Theorem 4, bounded frequency of every taxon in the expander construction. -/
theorem bounded_occurrence (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid)
    (Δ : ℕ) (deg : ∀ v, sourceDegree D v ≤ Δ) (t : ℕ) :
    occurrence (observations k D true) t ≤ max (Δ*(localSize k+1)) (localSize k+1+40*linkSize k) := by
  exact AllLevelsAPX.bounded_occurrence k hk D ok Δ deg t

/-- Corollary 5, objective bound in the two L-reductions from maximum acyclic subgraph. -/
theorem l_constants (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid) :
    targetOpt k (observations k D false) ≤ (2*localSize k+1)*sourceOpt D ∧
    targetOpt k (observations k D true) ≤ (2*(localSize k+80*linkSize k)+1)*sourceOpt D := by
  exact AllLevelsAPX.l_constants k hk D ok

end AllLevelsAPXChallenge
