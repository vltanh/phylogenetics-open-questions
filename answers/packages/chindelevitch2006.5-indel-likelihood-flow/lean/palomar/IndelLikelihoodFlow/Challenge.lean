import IndelLikelihoodFlow.Model

open IndelLikelihoodFlow Finset

namespace IndelLikelihoodFlowChallenge

theorem repeated_destination_columns (b : Branch) (past : Label) :
    b.entry past .conservation = b.entry past .starredConservation ∧
    b.entry past .deletion = b.entry past .starredDeletion ∧
    b.entry past .insertion = b.entry past .starredInsertion := by
  sorry

theorem unique_interface_weight {m : ℕ} (b : Interface m) (table : Tables m)
    (S T : Finset (State m)) (s t : State m)
    (h : b.Factors table S T) (hs : s ∈ S) (ht : t ∈ T) :
    before b table s (b.u s, b.v t) * after b table (b.u s, b.v t) t =
      kernel table s t ∧
    ∀ z, z ≠ (b.u s, b.v t) → before b table s z * after b table z t = 0 := by
  sorry

theorem sum_interface_weight {m : ℕ} (b : Interface m) (table : Tables m)
    (S T : Finset (State m)) (s t : State m)
    (h : b.Factors table S T) (hs : s ∈ S) (ht : t ∈ T) :
    ∑ z ∈ (S.image b.u).product (T.image b.v),
      before b table s z * after b table z t = kernel table s t := by
  sorry

theorem path_decomposition {n m : ℕ} (g : Trellis n m) (f : Fin m → ℚ)
    (hf : unitFlow g f) :
    ∃ paths : List (List (Fin m) × ℚ),
      (∀ p ∈ paths, g.pathFrom g.starts p.1 ∧ 0 ≤ p.2) ∧
      (paths.map Prod.snd).sum = 1 ∧
      ∀ e, (paths.map fun p => p.2 * pathVector p.1 e).sum = f e := by
  sorry

theorem integral_optimum {n m : ℕ} (g : Trellis n m) (cost : Fin m → ℚ)
    (feasible : ∃ f, unitFlow g f) :
    ∃ path, g.pathFrom g.starts path ∧ unitFlow g (pathVector path) ∧
      ∀ f, unitFlow g f → flowCost cost (pathVector path) ≤ flowCost cost f := by
  sorry

theorem rank_one_pivot {S T : Type} (K : S → T → ℚ) (s0 : S) (t0 : T)
    (hp : 0 < K s0 t0) (hn : ∀ s t, 0 ≤ K s t) :
    (∃ f : S → ℚ, ∃ g : T → ℚ, (∀ s, 0 ≤ f s) ∧ (∀ t, 0 ≤ g t) ∧
      ∀ s t, K s t = f s * g t) ↔
    (∀ s t, K s t * K s0 t0 = K s t0 * K s0 t) := by
  sorry

theorem independent_cut_objectives {S T : Type} (left : Finset S) (right : Finset T)
    (f : S → ℚ) (g : T → ℚ) (s0 : S) (t0 : T)
    (hs : s0 ∈ left) (_ht : t0 ∈ right)
    (hf : ∀ s ∈ left, 0 ≤ f s ∧ f s ≤ f s0)
    (hg : ∀ t ∈ right, 0 ≤ g t ∧ g t ≤ g t0) :
    (∀ s ∈ left, ∀ t ∈ right, f s * g t ≤ f s0 * g t0) ∧
    (∑ s ∈ left, ∑ t ∈ right, f s * g t) =
      (∑ s ∈ left, f s) * (∑ t ∈ right, g t) := by
  sorry

theorem independent_cut_posterior {S T : Type} (left : Finset S) (right : Finset T)
    (f : S → ℚ) (g : T → ℚ)
    (hf : 0 < ∑ s ∈ left, f s) (hg : 0 < ∑ t ∈ right, g t) :
    ∀ s ∈ left, ∀ t ∈ right,
      f s * g t / (∑ x ∈ left, ∑ y ∈ right, f x * g y) =
        (f s / (∑ x ∈ left, f x)) * (g t / (∑ y ∈ right, g y)) := by
  sorry

end IndelLikelihoodFlowChallenge
