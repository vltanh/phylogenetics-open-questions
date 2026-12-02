import SharedSelection.Defs

namespace SharedSelectionChallenge

open SharedSelection
open scoped BigOperators

/-- Equation (1) follows by pushing the edge covariance through path sums. -/
theorem tip_covariance {n r : ℕ} (T : RootedTopology n) (b : Lengths n)
    (w : Clade n → Fin r → ℝ) (λ : Fin r → ℝ) :
    (fun i j => ∑ C ∈ T.clades, ∑ D ∈ T.clades,
      indicator C i * incrementCov b w λ C D * indicator D j) =
      covariance T b (cumulative T w) λ := by
  sorry

/-- Proposition 2, the deterministic time change giving effective OU depths. -/
theorem ou_depth_strict_mono (α σ H : ℝ) (ha : 0 < α) (hs : 0 < σ) :
    StrictMono (ouDepth α σ H) := by
  sorry

/-- The Brownian covariance identifies positive edge lengths and rooted clades. -/
theorem brownian_recovers_tree {n : ℕ} (hn : 2 ≤ n)
    (T U : RootedTopology n) (b b' : Lengths n) (hc : isClock T b) (hc' : isClock U b')
    (hb : ∀ C ∈ T.clades, 0 < b C) (hb' : ∀ C ∈ U.clades, 0 < b' C)
    (heq : brownian T b = brownian U b') : sameTree T U b b' := by
  sorry

/-- Theorem 1, including identification of the environmental covariance. -/
theorem diagonal_contrast_recovery {n r : ℕ} (hn : 2 ≤ n)
    (T U : RootedTopology n) (b b' : Lengths n) (V : Exposure n r)
    (λ λ' : Fin r → ℝ) (reference : Fin n)
    (hk : ∀ u : Fin r → ℝ, (∀ i, contrasts reference V u i = 0) →
      ∃ c : ℝ, ∀ i j, environmental V u i j = c)
    (ha : admissible T b λ) (ha' : admissible U b' λ')
    (heq : covariance T b V λ = covariance U b' V λ') :
    sameTree T U b b' ∧ environmental V λ = environmental V λ' := by
  sorry

/-- Every nonnegative single exposure, including a constant one, permits recovery. -/
theorem one_exposure_recovery {n : ℕ} (hn : 2 ≤ n)
    (T U : RootedTopology n) (b b' : Lengths n) (V : Exposure n 1)
    (λ λ' : Fin 1 → ℝ) (hv : ∀ i, 0 ≤ V i 0)
    (ha : admissible T b λ) (ha' : admissible U b' λ')
    (heq : covariance T b V λ = covariance U b' V λ') :
    sameTree T U b b' ∧ environmental V λ = environmental V λ' := by
  sorry

/-- Theorem 2, membership of a supplied covariance. -/
theorem covariance_feasibility {n r : ℕ} (T : RootedTopology n)
    (V : Exposure n r) (S : Covariance n) :
    (∃ b λ, admissible T b λ ∧ covariance T b V λ = S) ↔
      ∃ b λ h ε, 0 < ε ∧ ε ≤ 1 ∧ commonHeight T b h ∧
        (∀ C ∈ T.clades, ε ≤ b C) ∧ (∀ g, 0 ≤ λ g) ∧ covariance T b V λ = S := by
  sorry

/-- Theorem 2, normalization for comparing two topologies at unknown heights. -/
theorem collision_feasibility {n r : ℕ} (T U : RootedTopology n)
    (V : Exposure n r) :
    (∃ b b' λ λ', admissible T b λ ∧ admissible U b' λ' ∧
      covariance T b V λ = covariance U b' V λ') ↔
    (∃ b b' λ λ', isClock T b ∧ isClock U b' ∧
      (∀ C ∈ T.clades, 1 ≤ b C) ∧ (∀ C ∈ U.clades, 1 ≤ b' C) ∧
      (∀ g, 0 ≤ λ g) ∧ (∀ g, 0 ≤ λ' g) ∧
      covariance T b V λ = covariance U b' V λ') := by
  sorry

/-- The strictly positive collision in Example 1, at the same prescribed height. -/
theorem quartet_collision (h a η : ℝ) (ha : 0 < a) (hah : a < h) (hη : 0 < η) :
    ∃ (T U : RootedTopology 4),
      T.clades = quartetTips ∪ quartetPairsA ∧ U.clades = quartetTips ∪ quartetPairsB ∧
      ∃ (b b' : Lengths 4) (λ λ' : Fin 4 → ℝ),
        (∀ C ∈ T.clades, b C = if C ∈ quartetPairsA then a else h - a) ∧
        (∀ C ∈ U.clades, b' C = if C ∈ quartetPairsB then a else h - a) ∧
        (∀ g, λ g = if g = 0 ∨ g = 1 then η else η + a) ∧
        (∀ g, λ' g = if g = 0 ∨ g = 1 then η + a else η) ∧
        commonHeight T b h ∧ commonHeight U b' h ∧
        covariance T b quartetV λ = covariance U b' quartetV λ' := by
  sorry

end SharedSelectionChallenge
