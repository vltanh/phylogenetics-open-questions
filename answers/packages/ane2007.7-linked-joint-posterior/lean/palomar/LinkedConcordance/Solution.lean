import LinkedConcordance.Defs

noncomputable section

open scoped BigOperators
open MeasureTheory LinkedConcordance

namespace LinkedConcordanceChallenge

theorem root_system_unique {U : Type*} [Fintype U] [DecidableEq U]
    (p : Matrix U U ℝ) (exit : U → ℝ) (hp : substochastic p)
    (htransient : ∃ b : ℕ, ∃ r : ℝ, r < 1 ∧
      ∀ i, ∑ j, (p ^ b) i j ≤ r) :
    ∃! f : U → ℝ, ∀ i, f i = exit i + ∑ j, p i j * f j := by
  sorry

theorem parity_on_branches {n k b : ℕ}
    (descendants : Fin k → Fin b → Finset (Samples n))
    (a : Mask n k) (root : Fin k → Sign) (edge : Fin k → Fin b → Sign)
    (y : Pattern n k)
    (hy : ∀ j i, sign (y j i) =
      sign (root j) * ∏ e : Fin b, if i ∈ descendants j e then sign (edge j e) else 1) :
    character a y =
      (∏ j, sign (root j) ^ (a j).card) *
        ∏ j, ∏ e : Fin b,
          if (descendants j e ∩ a j).card % 2 = 1 then sign (edge j e) else 1 := by
  sorry

theorem marked_fourier_inversion {n k : ℕ} {H : Type*}
    (joint : Pattern n k → H → ℝ)
    (odd_vanishes : ∀ a h, ¬ evenMask a → coefficient joint a h = 0)
    (y : Pattern n k) (h : H) :
    inversion (coefficient joint) y h = joint y h := by
  sorry

theorem posterior_inversion {n k : ℕ} {S H : Type*} [Fintype S] [Fintype H]
    (joint : S → Pattern n k → H → ℝ) (prior : S → ℝ)
    (odd_vanishes : ∀ s a h, ¬ evenMask a → coefficient (joint s) a h = 0)
    (y : Pattern n k) (s : S) (h : H)
    (positiveEvidence : 0 < ∑ s', ∑ h', prior s' * joint s' y h') :
    posteriorWeight prior (fun s' => inversion (coefficient (joint s')) y) s h =
      posteriorWeight prior (fun s' => joint s' y) s h := by
  sorry

theorem epoch_truncation {U : Type*} [Fintype U] [DecidableEq U]
    (b : Matrix U U ℝ) (t L : ℝ) (ht : 0 ≤ t) (hL : 0 < L)
    (hp : substochastic (1 + L⁻¹ • b))
    (v : U → ℝ) (hv : ∀ j, |v j| ≤ 1) (bound : ℕ) (i : U) :
    |∑ j, (epochEntry b t i j -
        truncatedEntry (1 + L⁻¹ • b) (L * t) bound i j) * v j| ≤
      1 - ∑ a ∈ Finset.range (bound + 1), poissonTerm (L * t) a := by
  sorry

theorem clock_moment_integral (c nu d : ℝ) (hc : 0 < c) (hnu : 0 < nu)
    (hd : 0 ≤ d) :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-4 * nu * (d + t)) *
        (c * Real.exp (-c * t))) = clockMoment c nu d := by
  sorry

theorem clock_moment_order (c nu d₁ d₂ : ℝ) (hc : 0 < c) (hnu : 0 < nu) :
    clockMoment c nu d₁ > clockMoment c nu d₂ ↔ d₁ < d₂ := by
  sorry

end LinkedConcordanceChallenge
