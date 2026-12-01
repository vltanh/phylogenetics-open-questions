module
public import AllLevelsAPX.Defs
public section
namespace AllLevelsAPX
open Finset
open scoped Classical BigOperators

theorem lift_frame (k n : ℕ) (hk : 1 ≤ k) (N : Network) (hN : Valid N n k)
    (f : ℕ → ℕ) (hf : restrictedInjection k n f) (display : realizesFrame k N f) :
    jointPlacement k N f := by
  sorry

theorem local_count (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid) (b : Bool) :
    (observations k D b).card = baseline k D b + D.A.length := by
  sorry

theorem repair (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid) (b : Bool)
    (N : Network) (hN : Valid N (support (observations k D b)).card k) :
    ∃ rank : ℕ → ℕ, Set.InjOn rank (↑(range D.n) : Set ℕ) ∧
      score N (renumbered (observations k D b)) ≤ baseline k D b + forward D rank := by
  sorry

theorem canonical (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid) (b : Bool)
    (rank : ℕ → ℕ) (hr : Set.InjOn rank (↑(range D.n) : Set ℕ)) :
    ∃ N : Network, Valid N (support (observations k D b)).card k ∧ oneBlob N ∧
      score N (renumbered (observations k D b)) = baseline k D b + forward D rank := by
  sorry

theorem affine_optimum (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid) (b : Bool) :
    targetOpt k (observations k D b) = baseline k D b + sourceOpt D := by
  sorry

theorem bounded_occurrence (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid)
    (Δ : ℕ) (deg : ∀ v, sourceDegree D v ≤ Δ) (t : ℕ) :
    occurrence (observations k D true) t ≤ max (Δ*(localSize k+1)) (localSize k+1+40*linkSize k) := by
  sorry

theorem l_constants (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid) :
    targetOpt k (observations k D false) ≤ (2*localSize k+1)*sourceOpt D ∧
    targetOpt k (observations k D true) ≤ (2*(localSize k+80*linkSize k)+1)*sourceOpt D := by
  sorry

end AllLevelsAPX
