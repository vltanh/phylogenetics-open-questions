import ProfileAnnealing.Defs

set_option autoImplicit false

namespace ProfileAnnealingChallenge

open ProfileAnnealing

open scoped BigOperators

theorem singleton_run_count (x : List Kind) : charges .none x = isolated x := by
  sorry

theorem pattern_multiplicity {a b g h : ℕ} (left : Fin a → Fin g) (right : Fin b → Fin h)
    (U : Fin g → ℕ → Bool) (V : Fin h → ℕ → Bool) (steps : List Step) :
    (∑ i : Fin a, ∑ j : Fin b, isolated (pairTrace (U (left i)) (V (right j)) steps 0 0)) =
      ∑ u : Fin g, ∑ v : Fin h, classSize left u * classSize right v *
        charges .none (pairTrace (U u) (V v) steps 0 0) := by
  sorry

theorem singleton_history (mask : ℕ → Bool) (steps : List Step) :
    reconstructed mask (history steps).1 (history steps).2 =
      lastRun .none (pairTrace (fun _ => true) mask steps 0 0) := by
  sorry

theorem partition_recurrence {A B : Type} (initial : Finset A) (continuations : A → Finset B)
    (η : ℝ) (edge : A → ℝ) (rest : A → B → ℝ) :
    (∑ a ∈ initial, ∑ b ∈ continuations a, Real.exp (-(η*(edge a + rest a b)))) =
      ∑ a ∈ initial, Real.exp (-(η*edge a)) *
        (∑ b ∈ continuations a, Real.exp (-(η*rest a b))) := by
  sorry

theorem marked_balance {β η e₁ e₂ p₁ p₂ z : ℝ}
    (h₁ : 0 < p₁) (h₂ : 0 < p₂) (hz : 0 < z) :
    flow β η e₁ e₂ p₁ p₂ z = flow β η e₂ e₁ p₂ p₁ z := by
  sorry

theorem duplicate_transfer_direction (q t : ℕ) (u v e : ℝ)
    (interior₁ : 0 < t) (interior₂ : t < q) (nonneg : 0 ≤ e) :
    (∀ k, t ≤ k → k < q →
        transferEnergy q u v e (k+1) ≤ transferEnergy q u v e k) ∨
    (∀ k, 0 < k → k ≤ t →
        transferEnergy q u v e (k-1) ≤ transferEnergy q u v e k) := by
  sorry

theorem duplicates_no_barrier {L : Type} {D : ℕ} (words : Fin D → List L)
    (x y : List L) (onlyTwo : ∀ i, words i = x ∨ words i = y)
    (subst : L → L → ℝ) (symm : ∀ a b, subst a b = subst b a)
    (gap δ : ℝ) (ownX : selfOptimal subst gap δ x) (ownY : selfOptimal subst gap δ y)
    (A : Alignment L D) (legal : valid words A) :
    let E := score subst gap δ
    ∃ B : Alignment L D, valid words B ∧
      (∀ C, valid words C → E B ≤ E C) ∧
      ∃ k ≤ D*(D-1)+1, Route
        (fun C C' => valid words C ∧ valid words C' ∧ allows words x C C' ∧ E C' ≤ E C)
        k A B := by
  sorry

theorem near_optimal_count {n r : ℕ} (hn : 0 < n) (hr : r < n) :
    ((paths n).filter (fun p => matchesWW n p = n-r)).card ≤ (2*n*(6*n+1))^(2*r) := by
  sorry

theorem cold_jump {n : ℕ} (hn : 0 < n) {δ τ : ℝ} (nonneg : 0 ≤ δ) (cool : 0 ≤ τ) :
    let z := ∑ p ∈ paths n, boltzmann n δ τ p
    let q := (1 + Real.sqrt 2)^(6*n) * Real.exp (-(7*τ*n))
    let t := (2*(n : ℝ)*(6*n+1))^2 * Real.exp (-(23*τ))
    (∑ p ∈ (paths n).filter (fun p => 0 < matchesWW n p), boltzmann n δ τ p) / z
      ≥ 1 - min 1 q ∧
    (t < 1 → boltzmann n δ τ (best n) / z ≥ 1 / (1 + t/(1-t) + q)) := by
  sorry

end ProfileAnnealingChallenge
