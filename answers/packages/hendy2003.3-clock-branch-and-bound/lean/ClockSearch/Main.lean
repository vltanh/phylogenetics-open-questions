import ClockSearch.Search
import CherryBounds.Main

noncomputable section
open Finset

namespace ClockSearch

/-- Finite dyadic approximation of the actual ranked Markov likelihood.
The finite chart family is explicit. Nonempty pendant spans give positive
likelihood. Its midpoint is a model with finite positive lengths on every
actual edge when the supplied rank sets are valid clock crossing intervals;
that graph interpretation is documented separately in the manuscript. -/
theorem finite_clock_dyadic_epsilon {S E A M T : Type*}
    [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype M] [Fintype T] [Nonempty T] {N B : ℕ}
    (π : Stationary S) (trees : T → Tree E A) (ranks : T → E → Finset M)
    (data : Fin N → A → S) (hB : ∀ t, (trees t).edges ≤ B)
    (hspans : ∀ t, PendantSpans (ranks t) (trees t))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ((N:ℝ)*B*Fintype.card M)/(2:ℝ)^(D+1) ≤ ε ∧
      ∃ t : T, ∃ v : M → Fin (2^D),
        Interior (boxCenter (gridLo (2^D) v) (gridHi (2^D) v)) ∧
        0 < rankedLikelihood π (trees t) (ranks t) data
          (boxCenter (gridLo (2^D) v) (gridHi (2^D) v)) ∧
        ∀ u z, Cube z → rankedLikelihood π (trees u) (ranks u) data z ≤
          rankedLikelihood π (trees t) (ranks t) data
            (boxCenter (gridLo (2^D) v) (gridHi (2^D) v))+ε := by
  have hlip : ∀ t, CubeLipschitz (rankedLikelihood π (trees t) (ranks t) data)
      ((N:ℝ)*B*Fintype.card M) := by
    intro t z w hz hw δ hδ hzw
    have h := ranked_likelihood_lipschitz π (trees t) (ranks t) data z w hz hw δ hδ hzw
    have hb : ((trees t).edges:ℝ) ≤ B := by exact_mod_cast hB t
    have hm := mul_le_mul_of_nonneg_left hb (show 0 ≤ (N:ℝ) by positivity)
    have hm2 := mul_le_mul_of_nonneg_right hm (show 0 ≤ (Fintype.card M:ℝ) by positivity)
    exact h.trans (mul_le_mul_of_nonneg_right hm2 hδ)
  obtain ⟨D,hD,t,v,hv,hall⟩ := finite_dyadic_epsilon
    (fun t => rankedLikelihood π (trees t) (ranks t) data) (by positivity) hε hlip
  exact ⟨D,hD,t,v,hv,ranked_likelihood_positive π (trees t) (ranks t) (hspans t) data hv,hall⟩

end ClockSearch
