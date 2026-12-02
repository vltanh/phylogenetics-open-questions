import PooledQuartets.Core

/-! Draft statements. Proof development is deferred. -/

noncomputable section

namespace PooledQuartets

/-- Theorem 1, actual GM flattenings and compact matrices on a pooled marginal. -/
theorem pooled_rank {b g r j : ℕ} {S : Scaffold b g}
    (hr : 2 ≤ r) (hj : 0 < j) (M : MarkovLaw S r)
    (truth : Profile g) (pool : Fin j ↪ Fin g) (proposal : Profile j) :
    let score := j + poolErrors pool truth proposal
    IsScore S truth (pooledLabels pool proposal) score ∧
      (fullFlattening M truth pool proposal).rank = r ^ score ∧
      (compactMatrix M truth pool proposal).rank = 1 + (r-1) * score := by
  sorry

/-- Theorem 2, recovery and count of evaluations with one initial pool. -/
theorem decode_exact {g r : ℕ} (hg : 0 < g) (hr : 2 ≤ r)
    (truth pilot : Profile g) :
    ∃ calls, decode r pilot (exactRank r truth) = some (truth, calls) ∧
      calls ≤ 1 + errors truth (pilotTrials pilot (List.ofFn (fun i : Fin g => i)))
        * (ceilLogTwo g + 1) := by
  sorry

/-- Theorem 2, lower bound over adaptive arbitrary-marginal split queries. -/
theorem split_bit_lower_bound {b g : ℕ} (S : Scaffold b g) (hg : 0 < g)
    (pilot : Profile g) (strategy : Decision (MarginalQuery S) (Profile g))
    (hExact : ∀ truth, (strategy.run (splitBit truth)).1 = truth) :
    g ≤ (strategy.run (splitBit pilot)).2 := by
  sorry

/-- Theorem 3, numerical ranks under the coordinate bound supplied by Weyl. -/
theorem gapped_rank {d : ℕ} (σ empirical : Fin d → ℝ) (τ γ ε : ℝ)
    (hτ : 0 < τ) (hε : 0 ≤ ε) (hgap : ε < min τ (γ - τ))
    (nonneg : ∀ i, 0 ≤ σ i) (positive_gap : ∀ i, 0 < σ i → γ ≤ σ i)
    (error : ∀ i, |empirical i - σ i| ≤ ε) :
    aboveThreshold empirical τ = aboveThreshold σ 0 ∧ ∀ i, empirical i ≠ τ := by
  sorry

end PooledQuartets
