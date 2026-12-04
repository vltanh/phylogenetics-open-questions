import NonclockCovariance.Defs

set_option autoImplicit false

open scoped BigOperators

namespace NonclockCovarianceChallenge

open NonclockCovariance

/-- Equation (2) for a single pair of nonzero equal marks. -/
theorem single_pair_attenuation {n : ℕ} (gene : Genealogy n) (p : LeafPair n)
    (mark : Nucleotide) (hne : mark ≠ 0) :
    attenuation gene [pairMark p mark] = Real.exp (-length gene p) := by
  sorry

/-- The three joint JC rewards before integrating over the genealogy. -/
theorem joint_attenuations {n : ℕ} (gene : Genealogy n) (p q : LeafPair n) :
    let u := pairMark p firstChar
    let v := pairMark q firstChar
    let w := pairMark q secondChar
    attenuation gene [u, v] = Real.exp (-length gene p - length gene q) ∧
    attenuation gene [addMarks u v] =
      Real.exp (-length gene p - length gene q + 2 * overlap gene p q) ∧
    attenuation gene [addMarks u w] =
      Real.exp (-length gene p - length gene q + overlap gene p q) := by
  sorry

/-- The exact covariance of equal-sized independent loci with linked sites. -/
theorem locus_covariance (m k : ℕ) (hm : 0 < m) (hk : 0 < k)
    (meanI meanJ sameSite sameGene : ℝ) :
    averageCovariance m k meanI meanJ sameSite sameGene =
      (sameGene - meanI * meanJ) / (m : ℝ) +
      (sameSite - sameGene) / ((m : ℝ) * (k : ℝ)) := by
  sorry

/-- The finite-epoch operator satisfies the killed jump-generator ODE. -/
theorem finite_epoch_ode {ι : Type} [Fintype ι] [DecidableEq ι]
    (epoch : Epoch ι) (far : ι → ℝ) (t : ℝ) (i : ι) :
    HasDerivAt (fun s : ℝ => epochOperator epoch s far i)
      ((epoch.generator.mulVec (epochOperator epoch t far)) i) t := by
  sorry

/-- The first exponential waiting time gives the ancestral equation (3). -/
theorem ancestral_waiting_time {ι : Type} [Fintype ι] [DecidableEq ι]
    (epoch : Epoch ι) (h : ι → ℝ) (i : ι)
    (positive : 0 < exitRate epoch i + epoch.reward i) :
    (∫ t : ℝ in Set.Ioi 0,
        Real.exp (-(exitRate epoch i + epoch.reward i) * t) *
        (∑ j, epoch.jump i j * h j)) =
      ancestralEquation epoch h i := by
  sorry

/-- The within-locus conditional delta coefficient in equation (7). -/
theorem within_gene_delta {n : ℕ} (gene : Genealogy n) (p q : LeafPair n) :
    deltaWithinGene gene p q =
      (Real.exp (2 * overlap gene p q) + 2 * Real.exp (overlap gene p q) - 3) / 3 := by
  sorry

/-- The last root waiting time gives the sharp integrability boundary. -/
theorem last_root_wait_integrable (r c : ℝ) (hr : 0 ≤ r) (hc : 0 < c) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ => c * Real.exp ((4 * r - c) * t)) (Set.Ioi 0) ↔ 4 * r < c := by
  sorry

end NonclockCovarianceChallenge
