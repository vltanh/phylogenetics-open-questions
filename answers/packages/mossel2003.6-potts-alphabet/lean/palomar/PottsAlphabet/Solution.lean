import PottsAlphabet.Core

namespace PottsAlphabet

noncomputable section

open scoped BigOperators

/-- Theorem 1, necessary and sufficient condition for deterministic lumps with resets. -/
theorem sharp_reset_condition {q Q : ℕ} («λ» η : ℝ) (hSize : q < Q)
    («hλ» : admissible q «λ») (hη : admissible Q η) (hη₀ : η ≠ 0) :
    admissibleReset q Q «λ» η ↔
      ∃ (f : Fin Q → Fin q) (r : Fin q → ℝ) (t : ℝ),
        Function.Surjective f ∧ resetLaw r ∧ 0 ≤ t ∧ t ≤ 1 ∧
        resetMixture (lumped f η) r t = potts q «λ» := by
  -- Subtract two rows to fix the retain probability, then compare the maximum block mass.
  sorry

/-- Theorem 1, finite boundary comparison from a common independent reset mixture. -/
theorem reset_boundary_kernel {b q Q : ℕ} («λ» η : ℝ) (f : Fin Q → Fin q) (r : Fin q → ℝ) (t : ℝ)
    (hb : 2 ≤ b) («hλ» : admissible q «λ») (hη : admissible Q η)
    (hr : resetLaw r) (ht : 0 ≤ t ∧ t ≤ 1)
    (mix : resetMixture (lumped f η) r t = potts q «λ») :
    ∀ n, ∃ K : BoundaryKernel b Q q n, isBoundaryKernel K ∧
      ∀ i y, y ∈ boundarySet b q n →
        boundaryPush K (boundaryMass b (potts Q η) n i) y =
          boundaryMass b (potts q «λ») n (f i) y := by
  -- Retain the independently flagged root component and fill the first cut subtrees from the reset law.
  sorry

/-- Equation (2), signed eigenvalue form of the transfer criterion. -/
theorem reset_spectral_threshold {q Q : ℕ} («λ» η : ℝ) (hqQ : q < Q)
    («hλ» : admissible q «λ») (hη : admissible Q η) (sameSign : 0 < «λ» * η) :
    admissibleReset q Q «λ» η ↔
      |η| ≥ imbalanceFactor q Q * |«λ»| / (1 + (imbalanceFactor q Q - 1) * «λ») := by
  -- The denominator is positive and the right side is at least |λ|.
  sorry

/-- Section 2, strict improvement over the divisible-roundup fixed-noise certificate. -/
theorem strict_roundup_improvement {q Q : ℕ} («λ» : ℝ) (hq : 2 ≤ q) (hqQ : q < Q) (notDivisible : ¬ q ∣ Q)
    («hλ₀» : 0 < «λ») («hλ₁» : «λ» < 1) :
    imbalanceFactor q Q * «λ» / (1 + (imbalanceFactor q Q - 1) * «λ») <
      1 - (1 - «λ») / imbalanceFactor q Q := by
  -- Compare the two increases above λ using imbalanceFactor > 1.
  sorry

/-- Theorem 2, a common same-eigenvalue channel comparison for a prescribed root pair. -/
theorem one_level_kernel {b q Q : ℕ} («λ» : ℝ) (x y : Fin Q) (i j : Fin q)
    (qb : 2 ≤ q) (hQ : q < Q) («hλ» : admissible Q «λ»)
    (differentLarge : x ≠ y) (differentSmall : i ≠ j) :
    ∃ K : BoundaryKernel b Q q 1, isBoundaryKernel K ∧
      ∀ z ∈ boundarySet b q 1,
        boundaryPush K (boundaryMass b (potts Q «λ») 1 x) z =
          boundaryMass b (potts q «λ») 1 i z ∧
        boundaryPush K (boundaryMass b (potts Q «λ») 1 y) z =
          boundaryMass b (potts q «λ») 1 j z := by
  -- Keep the two designated child outcomes and use all other colors as a common random reset.
  sorry

/-- Theorem 3, deterministic equal-size lumps are forced by the uniform-root two-child law. -/
theorem sitewise_recoding {q Q : ℕ} («λ» η : ℝ) (B : Recoder Q q)
    («hλ» : admissible q «λ») (hη : admissible Q η) («hλ₀» : «λ» ≠ 0) (hη₀ : η ≠ 0)
    (hB : recoderLaw B)
    (hFork : ∀ i j k,
      forkMass B η i j k = potts q «λ» i j * potts q «λ» i k / (q : ℝ)) :
    «λ» = η ∧ ∃ f : Fin Q → Fin q, (∀ x j, B x j = if f x = j then 1 else 0) ∧
      (∀ j, blockFraction f j = 1 / (q : ℝ)) ∧ q ∣ Q := by
  -- Conditional two-child covariance forces all original rows given an output to agree, then nonzero λ forces singleton supports.
  sorry

/-- Theorem 4, one finite certificate gives all larger alphabets at the same eigenvalue. -/
theorem certificate_transfer {b Q L s : ℕ} («λ» a c : ℝ) (hb : 2 ≤ b) (hQ : 2 ≤ Q)
    (hL : 1 ≤ L) (hs : 1 ≤ s ∧ s ≤ b ^ L)
    («hλ» : 0 < «λ» ∧ «λ» < 1) (hr : 0 ≤ c ∧ c < a ∧ a ≤ 1)
    (cert : verifiesCertificate b Q L s «λ» a c) :
    ∀ Q' ≥ Q, ∀ n, ∀ i j : Fin Q', i ≠ j →
      a - c ≤ boundaryTV b Q' n «λ» i j := by
  -- Apply monotone type and flag couplings and induct on the number of blocks.
  sorry

/-- Section 4, the exact non-spectral numerical certificate. -/
theorem degree_sixty_four :
    verifiesCertificate 64 141 1 4 (1 / 9) (11 / 20) (49 / 20000) := by
  -- The depth-one probabilities are rational binomial tails evaluated by the companion replay.
  sorry

/-- Theorem 5, an explicit sufficient cutoff above the copy-percolation threshold. -/
theorem explicit_cutoff {b Q L : ℕ} («λ» : ℝ) (hb : 2 ≤ b) (hQ : 2 ≤ Q) (hL : 1 ≤ L)
    («hλ» : 0 < «λ» ∧ «λ» < 1) (hMean : 1 < (b : ℝ) * «λ»)
    (hHeight : 16 / cutoffTrueRate b «λ» ≤ ((b : ℝ) * «λ») ^ L)
    (hAlphabet : 2 * (1 - «λ») * (blockEdges b L : ℝ) ≤ (Q : ℝ) * cutoffFalseRate b L «λ») :
    verifiesCertificate b Q L 2 «λ» (cutoffTrueRate b «λ») (cutoffFalseRate b L «λ») := by
  -- Use the branching process second moment on the true side and two union bounds on the false side.
  sorry

end

end PottsAlphabet
