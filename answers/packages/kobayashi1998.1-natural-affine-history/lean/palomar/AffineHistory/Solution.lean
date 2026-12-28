module
public import AffineHistory.Heuristic
public section

namespace AffineHistoryChallenge
open AffineHistory

theorem future_exact {k} (h f : List (Mask k)) :
    future (ages h) f = projectedFuture h f := by
  exact AffineHistory.future_exact h f

theorem shape_characterization {k} (a b : Ages k) :
    (sameShape a b ↔ ∀ f, future a f = future b f) ∧
    (sameShape a b ↔ ∀ i, openings a {i} = openings b {i}) := by
  exact AffineHistory.shape_characterization a b

theorem realizes_shape {k m} (rank : Fin k → Fin m) (onto : Function.Surjective rank) :
    (∀ s ∈ blockHistory rank, s.Nonempty) ∧
    (∀ i, ((blockHistory rank).filter (fun s => decide (i ∈ s))).length = 1) ∧
    (∀ i, ages (blockHistory rank) i = (rank i).val) := by
  exact AffineHistory.realizes_shape rank onto

theorem completed_probe {k} (a : Ages k) (i : Fin k) :
    future a (probeFinish i) = openings a {i} + (k - 1) := by
  exact AffineHistory.completed_probe a i

theorem completed_shape {k} (a b : Ages k) :
    sameShape a b ↔ ∀ i, future a (probeFinish i) = future b (probeFinish i) := by
  exact AffineHistory.completed_shape a b

theorem probe_legal {k} (hk : 2 ≤ k) (i : Fin k) :
    (∀ s ∈ probeFinish i, s.Nonempty) ∧
    (∀ j, ((probeFinish i).filter (fun s => decide (j ∈ s))).length = 1) := by
  exact AffineHistory.probe_legal hk i

theorem affine_cost_shape {k} (a b : Ages k) (base : List (Mask k) → Nat)
    {g : Nat} (hg : 0 < g) : sameShape a b ↔
      ∀ i, base (probeFinish i) + g * future a (probeFinish i) =
        base (probeFinish i) + g * future b (probeFinish i) := by
  exact AffineHistory.affine_cost_shape a b base hg

theorem memory_lower_bound {k} (hk : 2 ≤ k) {M : Type*} (encode : List (Mask k) → M)
    (predict : M → Fin k → Nat) (base : List (Mask k) → Nat) {g : Nat} (hg : 0 < g)
    (correct : ∀ h, midpoint h → ∀ i, (∀ s ∈ probeFinish i, s.Nonempty) →
      predict (encode h) i = base (probeFinish i) + g * future (ages h) (probeFinish i)) :
    Nonempty (Shapes k ↪ M) := by
  exact AffineHistory.memory_lower_bound hk encode predict base hg correct

theorem memory_upper_bound (k : Nat) :
    ∃ (encode : List (Mask k) → Shapes k) (predict : Shapes k → List (Mask k) → Nat),
      ∀ h f, predict (encode h) f = projectedFuture h f := by
  exact AffineHistory.memory_upper_bound k

theorem pair_optimum {α} (c : Costs α) (q : Dir) (xs ys : List α) :
    IsLeast {n | ∃ p, isPairAlignment xs ys p ∧ pairCost c q p = n} (best c q xs ys) := by
  exact AffineHistory.pair_optimum c q xs ys

theorem heuristic_consistent {k α} (c : Costs α) (a : Ages k)
    (col : Column k α) (xs : Fin k → List α) :
    heuristic c a (fun _ => []) = 0 ∧
    heuristic c a (fun i => attach (col i) (xs i)) ≤
      edge c a col + heuristic c (move a (support col)) xs := by
  exact AffineHistory.heuristic_consistent c a col xs

theorem heuristic_admissible {k α} (c : Costs α) (h : List (Mask k)) (f : List (Column k α)) :
    heuristic c (ages h) (words f) ≤ projectedCost c h f := by
  exact AffineHistory.heuristic_admissible c h f

end AffineHistoryChallenge
