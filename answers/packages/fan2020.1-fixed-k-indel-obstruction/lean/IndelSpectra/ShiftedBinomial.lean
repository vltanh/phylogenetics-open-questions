import IndelSpectra.CentralBinomial

/-!
Normalized finite product experiments and their actual integer observations.
The baseline is arbitrary and may depend on the revealed mixture state.
-/

namespace IndelSpectra
noncomputable section
open scoped BigOperators Classical

theorem binomialOutcomeWeight_nonneg {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (z : BinomialOutcome n) : 0 ≤ binomialOutcomeWeight n z := by
  exact Finset.prod_nonneg (fun j _ => fairBinomial_nonneg _ _)

theorem binomialOutcomeWeight_normalized {ι : Type*} [Fintype ι]
    (n : ι → ℕ) : (∑ z : BinomialOutcome n, binomialOutcomeWeight n z) = 1 := by
  classical
  unfold binomialOutcomeWeight
  have hcoord : ∀ j, (∑ r : Fin (n j + 1), fairBinomial (n j) r.val) = 1 := by
    intro j
    rw [Fin.sum_univ_eq_sum_range]
    exact fairBinomial_normalized (n j)
  calc
    _ = ∏ j, ∑ r : Fin (n j + 1), fairBinomial (n j) r.val :=
      (Fintype.prod_sum (fun j (r : Fin (n j + 1)) => fairBinomial (n j) r.val)).symm
    _ = 1 := by simp [hcoord]

theorem shiftedBinomialPoint_injective {ι : Type*} (n : ι → ℕ) (b : ι → ℤ) :
    Function.Injective (shiftedBinomialPoint n b) := by
  intro z w h
  funext j
  apply Fin.ext
  have hj := congrFun h j
  change b j + ((z j).val : ℤ) = b j + ((w j).val : ℤ) at hj
  have heq := add_left_cancel hj
  exact_mod_cast heq

theorem shiftedBinomialMass_nonneg {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (b y : ι → ℤ) : 0 ≤ shiftedBinomialMass n b y := by
  classical
  unfold shiftedBinomialMass
  apply Finset.sum_nonneg
  intro z _
  split_ifs
  · exact binomialOutcomeWeight_nonneg n z
  · exact le_rfl

theorem shiftedBinomialMass_le_one {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (b y : ι → ℤ) : shiftedBinomialMass n b y ≤ 1 := by
  classical
  unfold shiftedBinomialMass
  rw [← binomialOutcomeWeight_normalized n]
  apply Finset.sum_le_sum
  intro z _
  split_ifs
  · exact le_rfl
  · exact binomialOutcomeWeight_nonneg n z

/-- The pushforward point mass is derived from injectivity, not assumed. -/
theorem shiftedBinomialMass_at_outcome {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (b : ι → ℤ) (z : BinomialOutcome n) :
    shiftedBinomialMass n b (shiftedBinomialPoint n b z) = binomialOutcomeWeight n z := by
  classical
  unfold shiftedBinomialMass
  rw [Finset.sum_eq_single z]
  · simp
  · intro w _ hw
    have hp : shiftedBinomialPoint n b w ≠ shiftedBinomialPoint n b z := by
      intro h
      exact hw (shiftedBinomialPoint_injective n b h)
    exact if_neg hp
  · simp

/-- The actual observation masses sum to one on their explicit finite support. -/
theorem shiftedBinomialMass_normalized {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (b : ι → ℤ) :
    (∑ y ∈ shiftedBinomialSupport n b, shiftedBinomialMass n b y) = 1 := by
  classical
  unfold shiftedBinomialSupport
  rw [Finset.sum_image (shiftedBinomialPoint_injective n b).injOn]
  simp_rw [shiftedBinomialMass_at_outcome]
  exact binomialOutcomeWeight_normalized n

theorem finite_binomial_experiment_normalized {Ω ι : Type*} [Fintype ι]
    (s : Finset Ω) (p : Ω → ℝ) (n : Ω → ι → ℕ) (hp : mass s p = 1) :
    (∑ x ∈ s, ∑ z : BinomialOutcome (n x), p x * binomialOutcomeWeight (n x) z) = 1 := by
  simp_rw [← Finset.mul_sum, binomialOutcomeWeight_normalized, mul_one]
  exact hp

theorem shiftedBinomialMass_zero_outside {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (b y : ι → ℤ) (hy : y ∉ shiftedBinomialSupport n b) :
    shiftedBinomialMass n b y = 0 := by
  classical
  have hnone : ∀ z : BinomialOutcome n, shiftedBinomialPoint n b z ≠ y := by
    intro z hz
    exact hy (Finset.mem_image.mpr ⟨z, Finset.mem_univ z, hz⟩)
  simp [shiftedBinomialMass, hnone]

theorem shiftedBinomialMass_normalized_on {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (b : ι → ℤ) (t : Finset (ι → ℤ))
    (ht : shiftedBinomialSupport n b ⊆ t) :
    (∑ y ∈ t, shiftedBinomialMass n b y) = 1 := by
  classical
  calc
    _ = ∑ y ∈ shiftedBinomialSupport n b, shiftedBinomialMass n b y :=
      (Finset.sum_subset ht (fun y _ hy => shiftedBinomialMass_zero_outside n b y hy)).symm
    _ = 1 := shiftedBinomialMass_normalized n b

/-- The finite mixture's actual observation masses are normalized on their union support. -/
theorem shiftedBinomialMixture_normalized {Ω ι : Type*} [Fintype ι]
    (s : Finset Ω) (p : Ω → ℝ) (n : Ω → ι → ℕ) (b : Ω → ι → ℤ)
    (hp : mass s p = 1) :
    (∑ y ∈ shiftedBinomialMixtureSupport s n b,
      mixtureMass s p (fun x => shiftedBinomialMass (n x) (b x) y)) = 1 := by
  classical
  unfold mixtureMass
  rw [Finset.sum_comm]
  calc
    _ = ∑ x ∈ s, p x := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [← Finset.mul_sum]
      have hsub : shiftedBinomialSupport (n x) (b x) ⊆ shiftedBinomialMixtureSupport s n b := by
        intro y hy
        exact Finset.mem_biUnion.mpr ⟨x, hx, hy⟩
      rw [shiftedBinomialMass_normalized_on (n x) (b x) _ hsub, mul_one]
    _ = 1 := hp

/-- Complete local mass bound for an actual shifted integer observation. -/
theorem shiftedBinomialMass_lower {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (b y : ι → ℤ) (M : ℕ) (A : ℝ)
    (hcenter : ∀ j, 0 < n j ∧ 0 ≤ y j-b j ∧ y j-b j ≤ (n j : ℤ) ∧
      8*binomialRadius (n j) (y j-b j).toNat ≤ n j ∧ n j ≤ M ∧
        binomialPenalty (n j) (y j-b j).toNat ≤ A) :
    (binomialLower M A)^(Fintype.card ι) ≤ shiftedBinomialMass n b y := by
  classical
  let z : BinomialOutcome n := fun j =>
    ⟨(y j-b j).toNat, by
      have h : (y j-b j).toNat ≤ n j := Int.toNat_le.mpr (hcenter j).2.2.1
      omega⟩
  have hz : shiftedBinomialPoint n b z = y := by
    funext j
    change b j + (((y j-b j).toNat : ℕ) : ℤ) = y j
    rw [Int.toNat_of_nonneg (hcenter j).2.1]
    omega
  rw [← hz, shiftedBinomialMass_at_outcome]
  change (binomialLower M A)^(Fintype.card ι) ≤
    coinKernel n (fun j => (z j).val)
  apply coinKernel_lower n (fun j => (z j).val) (binomialLower M A) (binomialLower_pos M A).le
  intro j
  obtain ⟨hn, hlo, hhi, hrad, hM, hA⟩ := hcenter j
  exact fairBinomial_uniform_lower (n j) (y j-b j).toNat M A hn
    (Int.toNat_le.mpr hhi) hrad hM hA

end
end IndelSpectra
