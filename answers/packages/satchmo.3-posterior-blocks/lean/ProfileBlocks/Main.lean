import ProfileBlocks.Defs

open scoped BigOperators

namespace ProfileBlocks

variable {V : Type*}

/-- Theorem 1: split a complete route at all successive designated anchors. -/
theorem interval_factorization
    (G : RouteModel V) (s t : V) (v : ℕ → V) (r a b : ℕ)
    (hZ : 0 < pathSum G s t) (horder : orderedAnchors G v r)
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ r) :
    blockPosterior G s t v a b =
      (pathSum G s (v a) * pathSum G (v b) t / pathSum G s t) *
        ∏ k ∈ Finset.Ico a b, pathSum G (v k) (v (k + 1)) := by
  sorry

/-- Theorem 1: the adjacent-anchor rectangles have total area linear in the full grid area. -/
theorem rectangle_bound
    {I : Type*} (bridges : Finset I) (di dj : I → ℕ) (m n : ℕ)
    (hi : (∑ k ∈ bridges, di k) ≤ m) (hj : (∑ k ∈ bridges, dj k) ≤ n) :
    (∑ k ∈ bridges, (1 + di k) * (1 + dj k)) ≤ bridges.card + m + n + m * n := by
  sorry

/-- Theorem 2: removing anchor requirements increases posterior mass. -/
theorem block_posterior_nested
    (G : RouteModel V) (s t : V) (v : ℕ → V) (hZ : 0 < pathSum G s t) :
    nestedConfidence (blockPosterior G s t v) := by
  sorry

/-- Theorem 2: the threshold test cuts out a suffix with nondecreasing first start. -/
theorem first_start_window (p : ℕ → ℕ → ℝ) (threshold : ℝ)
    (hn : nestedConfidence p) :
    Monotone (firstStart p threshold) ∧
      ∀ a b, 1 ≤ a → a ≤ b → (threshold ≤ p a b ↔ firstStart p threshold b ≤ a) := by
  sorry

/-- Theorem 2: the last allowed block is separated from its optimal prefix.
Natural subtraction interprets the prefix before anchor one as empty. -/
theorem optimal_mask_recurrence
    (g : ℕ → ℝ) (p : ℕ → ℕ → ℝ) (threshold : ℝ) (ell t b : ℕ)
    (hg : ∀ a, 0 ≤ g a) (hn : nestedConfidence p) (hl : 1 ≤ ell) :
    optimalReward g p threshold ell 0 b = 0 ∧
      optimalReward g p threshold ell t 0 = 0 ∧
        optimalReward g p threshold ell (t + 1) (b + 1) =
          sSup
            (insert (optimalReward g p threshold ell (t + 1) b)
              {x | ∃ a, 1 ≤ a ∧ firstStart p threshold (b + 1) ≤ a ∧
                a ≤ b + 2 - ell ∧
                x = prefixReward g (b + 1) +
                  optimalReward g p threshold ell t (a - 2) - prefixReward g (a - 1)}) := by
  sorry

/-- Theorem 2: simultaneous conditional support for every retained anchor. -/
theorem mask_coverage
    (G : RouteModel V) (s t : V) (v : ℕ → V) (ell B r : ℕ) (eps : ℝ)
    (blocks : List Block)
    (hZ : 0 < pathSum G s t) (hB : 1 ≤ B) (hell : 1 ≤ ell)
    (he0 : 0 ≤ eps) (he1 : eps < 1)
    (hf : allowed (blockPosterior G s t v) (1 - eps / (B : ℝ)) ell B r blocks) :
    1 - eps ≤ posterior G s t (fun path =>
      ∀ q ∈ blocks, visitsBlock v q.start q.stop path) := by
  sorry

end ProfileBlocks
