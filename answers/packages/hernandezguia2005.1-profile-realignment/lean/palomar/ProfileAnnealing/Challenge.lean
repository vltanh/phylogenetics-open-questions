import ProfileAnnealing.Defs

open scoped BigOperators Classical

namespace ProfileAnnealing

theorem singleton_run_count (x : List Kind) : charges .none x = isolated x := by
  sorry

theorem pattern_multiplicity {a b g h : ℕ} (left : Fin a → Fin g) (right : Fin b → Fin h)
    (U : Fin g → ℕ → Bool) (V : Fin h → ℕ → Bool) (steps : List Step) :
    (∑ i : Fin a, ∑ j : Fin b, isolated (pairTrace (U (left i)) (V (right j)) steps 0 0)) =
      ∑ u : Fin g, ∑ v : Fin h, classSize left u * classSize right v *
        charges .none (pairTrace (U u) (V v) steps 0 0) := by
  sorry

theorem projection_preserves_pair {L : Type} {D : ℕ} (s : Fin D → Bool)
    (A : Alignment L D) (i j : Fin D) (hi : s i = true) (hj : s j = true) :
    pairedVisible ((projection s A).map fun c => c i) ((projection s A).map fun c => c j) =
      pairedVisible (A.map fun c => c i) (A.map fun c => c j) := by
  sorry

theorem partition_recurrence {A B : Type} (initial : Finset A) (continuations : A → Finset B)
    (η : ℝ) (edge : A → ℝ) (rest : A → B → ℝ) :
    (∑ a ∈ initial, ∑ b ∈ continuations a, Real.exp (-(η*(edge a + rest a b)))) =
      ∑ a ∈ initial, Real.exp (-(η*edge a)) *
        (∑ b ∈ continuations a, Real.exp (-(η*rest a b))) := by
  sorry

theorem same_profiles_reverse {L : Type} {D : ℕ} (s : Fin D → Bool)
    (A B : Alignment L D)
    (hleft : projection s A = projection s B)
    (hright : projection (fun i => !(s i)) A = projection (fun i => !(s i)) B)
    (weight : Alignment L D → ℝ) (space : Finset (Alignment L D)) :
    (∑ C ∈ space, if projection s C = projection s A ∧
        projection (fun i => !(s i)) C = projection (fun i => !(s i)) A then weight C else 0) =
      ∑ C ∈ space, if projection s C = projection s B ∧
        projection (fun i => !(s i)) C = projection (fun i => !(s i)) B then weight C else 0 := by
  sorry

theorem marked_flow_min {β η e₁ e₂ p₁ p₂ z : ℝ}
    (h₁ : 0 < p₁) (hz : 0 < z) :
    flow β η e₁ e₂ p₁ p₂ z =
      min (Real.exp (-β*e₁) * p₁ * Real.exp (-η*e₂) / z)
        (Real.exp (-β*e₂) * p₂ * Real.exp (-η*e₁) / z) := by
  sorry

theorem marked_balance {β η e₁ e₂ p₁ p₂ z : ℝ}
    (h₁ : 0 < p₁) (h₂ : 0 < p₂) (hz : 0 < z) :
    flow β η e₁ e₂ p₁ p₂ z = flow β η e₂ e₁ p₂ p₁ z := by
  sorry

theorem marked_flow_positive {β η e₁ e₂ p₁ p₂ z : ℝ}
    (h₁ : 0 < p₁) (h₂ : 0 < p₂) (hz : 0 < z) :
    0 < flow β η e₁ e₂ p₁ p₂ z := by
  sorry

theorem no_reverse_support {β η e₁ e₂ p₁ z : ℝ} (h₁ : 0 < p₁) (hz : 0 < z) :
    flow β η e₁ e₂ p₁ 0 z = 0 := by
  sorry

theorem marked_mixture_balance {I : Type} (marks : Finset I)
    (mass forward reverse : I → ℝ) (balance : ∀ i ∈ marks, forward i = reverse i) :
    ∑ i ∈ marks, mass i * forward i = ∑ i ∈ marks, mass i * reverse i := by
  sorry

theorem duplicate_transfer_direction (q t : ℕ) (u v e : ℝ)
    (_interior₁ : 0 < t) (interior₂ : t < q) (nonneg : 0 ≤ e) :
    (∀ k, t ≤ k → k < q →
        transferEnergy q u v e (k+1) ≤ transferEnergy q u v e k) ∨
    (∀ k, 0 < k → k ≤ t →
        transferEnergy q u v e (k-1) ≤ transferEnergy q u v e k) := by
  sorry

theorem cold_jump_from_partition (best near outside q t : ℝ)
    (hbest : 0 < best) (hnear : 0 ≤ near) (houtside : 0 ≤ outside) (hq : 0 ≤ q) (ht : 0 ≤ t)
    (houter : outside ≤ q * best)
    (hinner : t < 1 → near ≤ best * (t / (1 - t))) :
    let total := best + near + outside
    1 - min 1 q ≤ (best + near) / total ∧
      (t < 1 → 1 / (1 + t / (1 - t) + q) ≤ best / total) := by
  sorry

end ProfileAnnealing
