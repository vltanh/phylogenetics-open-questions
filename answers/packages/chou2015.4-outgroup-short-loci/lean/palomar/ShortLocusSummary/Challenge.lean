module

public import ShortLocusSummary.Defs

set_option autoImplicit false

public section

open MeasureTheory
open scoped BigOperators ENNReal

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

theorem rooting_preserves_law
    {L : ℕ} (lengths : Fin 6 → ℝ) (_hpos : ∀ e, 0 ≤ lengths e)
    (x : Locus L) :
    rootedLocus lengths x =
      unrootedLocus 0 (fun e =>
        if e = 3 then cfnFlip (lengths 3 + lengths 5)
        else cfnFlip (lengths (Fin.castLE (by decide : 5 ≤ 6) e))) x := by
  sorry

theorem sample_margin
    {m : ℕ} (p : Fin m → Quartet → ℝ) (hp : ∀ j, isLaw (p j))
    (target : Quartet) (δ : ℝ) (hδ : 0 < δ)
    (hgap : ∀ j q, q ≠ target → δ ≤ p j target - p j q) :
    sampleError p target ≤ 2 * Real.exp (-(m : ℝ) * δ^2 / 2) := by
  sorry

theorem infer_law_normalized {L : ℕ} (x : Locus L) : isLaw (inferLaw x) := by
  sorry

theorem cfn_schedule_error {m : ℕ} (lengths : Fin m → ℕ)
    (p r : (j : Fin m) → Locus (lengths j) → ℝ) (hp : ∀ j, isLaw (p j))
    (target : Quartet) (g ε : ℝ) (hgap : 2 * ε < g)
    (hfixed : ∀ j q, q ≠ target → g ≤
      pushLaw (r j) inferLaw target - pushLaw (r j) inferLaw q)
    (hclose : ∀ j, totalVariation (p j) (r j) ≤ ε) :
    sampleError (fun j => pushLaw (p j) inferLaw) target ≤
      2 * Real.exp (-(m : ℝ) * (g - 2 * ε)^2 / 2) := by
  sorry

theorem recovery_margin
    {m : ℕ} (joint : Fin m → Quartet → Quartet → ℝ)
    (hjoint : ∀ j, isLaw (fun p : Quartet × Quartet => joint j p.1 p.2))
    (target : Quartet) (t err : ℝ) (_ht : 0 < t)
    (he : 2 * err < 1 - Real.exp (-t))
    (htrue : ∀ j, firstMarginal (joint j) = quartetMass t target)
    (herror : ∀ j, mismatch (joint j) ≤ err) :
    sampleError (fun j => secondMarginal (joint j)) target ≤
      2 * Real.exp (-(m : ℝ) * (1 - Real.exp (-t) - 2 * err)^2 / 2) := by
  sorry

end ShortLocusSummary
