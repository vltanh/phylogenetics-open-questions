module

public import ShortLocusSummary.Defs

@[expose] public section

open MeasureTheory

namespace ShortLocusSummary

theorem mode_equivalence
    (p : Quartet → ℝ) (hp : isLaw p) (q : Quartet) (hq : strictMode p q) :
    (∀ r, r ≠ q → astralScore p r < astralScore p q) ∧
    (∀ i j : Taxon, i ≠ j →
      ((∀ a b : Taxon, a ≠ b → njCriterion p i j ≤ njCriterion p a b)
        ↔ mate q i = j)) ∧
    (∀ r, r ≠ q → ingroupProfile (p r) < ingroupProfile (p q)) ∧
    (∀ r root, (r, root) ≠ (q, RootEdge.pendant 3) →
      fullProfile p r root < fullProfile p q (.pendant 3)) := by
  sorry

theorem rooting_preserves_law
    {L : ℕ} (lengths : Fin 6 → ℝ) (hpos : ∀ e, 0 ≤ lengths e)
    (x : Locus L) :
    rootedLocus lengths x =
      unrootedLocus 0 (fun e =>
        if e = 3 then cfnFlip (lengths 3 + lengths 5)
        else cfnFlip (lengths (Fin.castLE (by decide : 5 ≤ 6) e))) x := by
  sorry

theorem coalescent_window_bound
    {L : ℕ} {lengths : Fin 6 → ℝ} {h κ : ℝ}
    (hpos : ∀ e, 0 < lengths e) (hh : 0 < h) (hκ : 0 < κ)
    (hinternal : h < lengths 4 ∧ h < lengths 5)
    (window : MSCWindow L lengths h κ) :
    totalVariation window.locusMass (rootedLocus lengths)
      ≤ 3 * Real.exp (-κ * h) + 12 * (L : ℝ) * h := by
  sorry

/-- Published strict CFN maximum-likelihood gap at each fixed length,
combined over finitely many lengths. -/
theorem felsenstein_uniform
    (B : ℕ) (hB : 1 ≤ B) :
    ∃ ρ g : ℝ, 0 < ρ ∧ ρ < 1 / 2 ∧ 0 < g ∧
      ∀ L : ℕ, 1 ≤ L → L ≤ B → ∀ q : Quartet, q ≠ 1 →
        g ≤ pushLaw (rootedLocus (felsensteinLength ρ) : Locus L → ℝ)
            inferLaw 1 -
          pushLaw (rootedLocus (felsensteinLength ρ) : Locus L → ℝ)
            inferLaw q := by
  sorry

/-- Finite-sample Hoeffding estimate for independent categorical laws. -/
theorem sample_margin
    {m : ℕ} (p : Fin m → Quartet → ℝ) (hp : ∀ j, isLaw (p j))
    (target : Quartet) (δ : ℝ) (hδ : 0 < δ)
    (hgap : ∀ j q, q ≠ target → δ ≤ p j target - p j q) :
    sampleError p target ≤ 2 * Real.exp (-(m : ℝ) * δ^2 / 2) := by
  sorry

theorem uniform_schedule_counterexample
    (B : ℕ) (hB : 1 ≤ B) :
    ∃ ρ h κ δ : ℝ,
      0 < ρ ∧ ρ < 1 / 2 ∧ 0 < h ∧ 0 < κ ∧ 0 < δ ∧
      h < felsensteinLength ρ 4 ∧ h < felsensteinLength ρ 5 ∧
      ∀ (m : ℕ) (lengths : Fin m → ℕ),
        (∀ j, 1 ≤ lengths j ∧ lengths j ≤ B) →
        ∀ (windows : ∀ j, MSCWindow (lengths j) (felsensteinLength ρ) h κ),
          sampleError (fun j => pushLaw (windows j).locusMass inferLaw) 1
            ≤ 2 * Real.exp (-(m : ℝ) * δ^2 / 2) := by
  sorry

/-- The exponential bound implies eventual correct selection of the
specified mode under any sequence law with the stated prefix bounds. -/
theorem eventual_mode
    (law : Measure (ℕ → Quartet)) [IsProbabilityMeasure law]
    (target : Quartet) (δ : ℝ) (hδ : 0 < δ)
    (bound : ∀ m : ℕ,
      law {sample | ∃ q : Quartet, q ≠ target ∧
        counts (fun j : Fin m => sample j.val) target ≤
          counts (fun j : Fin m => sample j.val) q}
      ≤ ENNReal.ofReal (2 * Real.exp (-(m : ℝ) * δ^2 / 2))) :
    ∀ᵐ sample ∂law, ∃ first : ℕ, ∀ m : ℕ, first ≤ m →
      ∀ q : Quartet, q ≠ target →
        counts (fun j : Fin m => sample j.val) q <
          counts (fun j : Fin m => sample j.val) target := by
  sorry

theorem recovery_margin
    {m : ℕ} (joint : Fin m → Quartet → Quartet → ℝ)
    (hjoint : ∀ j, isLaw (fun p : Quartet × Quartet => joint j p.1 p.2))
    (target : Quartet) (t err : ℝ) (ht : 0 < t)
    (he : 2 * err < 1 - Real.exp (-t))
    (htrue : ∀ j, firstMarginal (joint j) = quartetMass t target)
    (herror : ∀ j, mismatch (joint j) ≤ err) :
    sampleError (fun j => secondMarginal (joint j)) target ≤
      2 * Real.exp (-(m : ℝ) * (1 - Real.exp (-t) - 2 * err)^2 / 2) := by
  sorry

theorem sharp_margin
    (t : ℝ) (ht : 0 < t) (target rival : Quartet) (hne : rival ≠ target) :
    ∃ joint : Quartet → Quartet → ℝ,
      isLaw (fun p : Quartet × Quartet => joint p.1 p.2) ∧
      firstMarginal joint = quartetMass t target ∧
      mismatch joint = (1 - Real.exp (-t)) / 2 ∧
      secondMarginal joint target = secondMarginal joint rival ∧
      (∀ q, q ≠ target → q ≠ rival →
        secondMarginal joint q < secondMarginal joint target) := by
  sorry

end ShortLocusSummary
