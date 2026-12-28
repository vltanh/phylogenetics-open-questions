module

public import BlobQueries.Oracle
public import BlobQueries.Table
public import BlobQueries.Sample

@[expose] public section

noncomputable section

namespace BlobQueries.Network

open Finset

variable {α V : Type} [DecidableEq V] {N : Model α V}


open Consensus MeasureTheory ProbabilityTheory

variable [DecidableEq α] [Fintype α] [Fintype V]
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- `thm:statistics` The empirical result is compared with the actual ancestor-graph bridge splits. -/
theorem empirical_network [Policy α] {p : QuartetRequest α → ConcordanceFactors}
    (ho : N.Honest (fun q => exactCF (p q))) (r s : α) (xs : List α) (hnd : (r :: s :: xs).Nodup)
    {M : ℕ} (hM : 0 < M) (X : QuartetRequest α → Fin 3 → Fin M → Ω → ℝ)
    (hobs : Observations μ p (reference p r s xs) X)
    (γ : ℝ) (hγ : 0 < γ) (hsep : ∀ q ∈ reference p r s xs, CFSeparated γ (p q)) :
    let run := fun ω => evalOracle
      (fun q => thresholdCF (γ / 2) (empiricalCF X ω q)) (estimate r s xs)
    (∀ ω, (∀ q ∈ (run ω).queries, q.Valid) ∧
      (run ω).queries.length ≤ budget (xs.length + 2)) ∧
    μ.real {ω | (run ω).value ≠ some (N.sides (r :: s :: xs).toFinset)} ≤
      6 * (budget (xs.length + 2) : ℝ) * Real.exp (-(M : ℝ) * γ ^ 2 / 8) := by
  have hp : Strict N.family p := by
    refine ⟨?_, ?_, ?_⟩
    · exact fun q h => (pattern _).1.symm.trans (ho.exact.first h)
    · exact fun q h => (pattern _).2.1.symm.trans (ho.exact.second h)
    · exact fun q h => (pattern _).2.2.symm.trans (ho.exact.third h)
  obtain ⟨hc, hr⟩ := empirical_tree hp hnd hM hobs γ hγ hsep
  rw [sides_consensus]
  exact ⟨fun ω => hc _, hr⟩

end BlobQueries.Network
