import CladeUncertainty.Swapping

namespace CladeUncertainty
open Finset

section FiniteLaw
variable {Ω : Type*} [Fintype Ω]

/-- A probability-preserving relabelling that negates a statistic gives a
symmetric law. No assumption about the statistic's distribution is used. -/
theorem mass_symmetric (p : Ω → ℝ) (z : Ω → ℤ) (e : Ω ≃ Ω)
    (hp : ∀ ω, p (e ω) = p ω) (hz : ∀ ω, z (e ω) = -z ω) (r : ℤ) :
    mass p z r = mass p z (-r) := by
  unfold mass
  calc
    (∑ ω, if z ω = r then p ω else 0) =
        ∑ ω, if z (e ω) = r then p (e ω) else 0 :=
      (Equiv.sum_comp e (fun ω => if z ω = r then p ω else 0)).symm
    _ = ∑ ω, if z ω = -r then p ω else 0 := by
      apply sum_congr rfl
      intro ω _
      rw [hp, hz]
      have h : -z ω = r ↔ z ω = -r := by omega
      simp only [h]

theorem first_moment_zero (p : Ω → ℝ) (z : Ω → ℤ) (e : Ω ≃ Ω)
    (hp : ∀ ω, p (e ω) = p ω) (hz : ∀ ω, z (e ω) = -z ω) :
    firstMoment p z = 0 := by
  have eq : firstMoment p z = -firstMoment p z := by
    unfold firstMoment
    calc
      (∑ ω, p ω * (z ω : ℝ)) = ∑ ω, p (e ω) * (z (e ω) : ℝ) :=
        (Equiv.sum_comp e (fun ω => p ω * (z ω : ℝ))).symm
      _ = -(∑ ω, p ω * (z ω : ℝ)) := by
        simp only [hp, hz, Int.cast_neg, mul_neg, sum_neg_distrib]
  linarith

end FiniteLaw

/-- The concrete descendant-block action supplies the symmetric null law. -/
theorem expanded_law_symmetric {ι α Ω : Type*} [DecidableEq ι] [DecidableEq α]
    [Fintype Ω] (blocks : ι → Finset α) (disjoint : DisjointBlocks blocks)
    (nonempty : ∀ i, (blocks i).Nonempty) (H : Ω → Finset (Finset ι))
    (A C : Finset α) (i j : ι) (a b : α) (ha : a ∈ blocks i) (hb : b ∈ blocks j)
    (hi : blocks i ⊆ A) (hj : blocks j ⊆ A)
    (p : Ω → ℝ) (e : Ω ≃ Ω) (hp : ∀ ω, p (e ω) = p ω)
    (action : ∀ ω, H (e ω) = swapFamily i j (H ω)) (r : ℤ) :
    mass p (fun ω => cladeScore ((H ω).image (expand blocks)) A C a b) r =
      mass p (fun ω => cladeScore ((H ω).image (expand blocks)) A C a b) (-r) := by
  apply mass_symmetric p _ e hp
  intro ω
  rw [action]
  exact expanded_block_swap blocks disjoint nonempty (H ω) A C i j a b ha hb hi hj

/-- If the two distinguished taxa entered in one lineage, every contrast
vanishes, including for descendants blocks of unequal sizes elsewhere. -/
theorem expanded_same_block_zero {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (blocks : ι → Finset α) (disjoint : DisjointBlocks blocks)
    (nonempty : ∀ i, (blocks i).Nonempty) (H : Finset (Finset ι))
    (A C : Finset α) (i : ι) (a b : α) (ha : a ∈ blocks i) (hb : b ∈ blocks i) :
    cladeScore (H.image (expand blocks)) A C a b = 0 := by
  rw [expanded_contrast blocks disjoint nonempty H A C i i a b ha hb]
  exact contrast_self H _ i

/-- Mixing over latent partitions preserves the symmetry; the mixing weights
can be completely different for different loci. -/
theorem mixture_mass_symmetric {Γ Ω : Type*} [Fintype Γ] [Fintype Ω]
    (w : Γ → ℝ) (p : Γ → Ω → ℝ) (z : Γ → Ω → ℤ)
    (symmetric : ∀ g r, mass (p g) (z g) r = mass (p g) (z g) (-r)) (r : ℤ) :
    (∑ g, w g * mass (p g) (z g) r) = ∑ g, w g * mass (p g) (z g) (-r) := by
  apply sum_congr rfl
  intro g _
  rw [symmetric g r]

/-- Under a product of symmetric one-locus laws, every labelled sign vector
at fixed magnitudes has the same weight. Zeros can be retained: they simply
duplicate all outcomes equally. -/
theorem product_sign_mass {ι : Type*} [Fintype ι] (p : ι → ℤ → ℝ)
    (symmetric : ∀ i r, p i (-r) = p i r) (a : ι → ℤ) (s : ι → Bool) :
    signMass p a s = ∏ i, p i (a i) := by
  unfold signMass
  apply prod_congr rfl
  intro i _
  cases h : s i <;> simp [signed, h, symmetric]

/-- An observation kernel preserves a block-swap law when the stated
equivariance is available. This is a sufficient condition, not a claim that
arbitrary gene-tree reconstruction methods satisfy it. -/
theorem observation_kernel_invariant {Ω Ψ : Type*} [Fintype Ω]
    (p : Ω → ℝ) (K : Ω → Ψ → ℝ) (e : Ω ≃ Ω) (f : Ψ ≃ Ψ)
    (hp : ∀ ω, p (e ω) = p ω)
    (hk : ∀ ω ψ, K (e ω) (f ψ) = K ω ψ) (ψ : Ψ) :
    (∑ ω, p ω * K ω (f ψ)) = ∑ ω, p ω * K ω ψ := by
  calc
    (∑ ω, p ω * K ω (f ψ)) = ∑ ω, p (e ω) * K (e ω) (f ψ) :=
      (Equiv.sum_comp e (fun ω => p ω * K ω (f ψ))).symm
    _ = ∑ ω, p ω * K ω ψ := by simp only [hp, hk]

/-- Inclusive upper-tail ranks give a conservative exact test, with ties and
without any distributional approximation. -/
theorem rank_calibration {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (t : Ω → ℕ) (k : ℕ) : (rejected t k).card ≤ k := by
  by_cases h : (rejected t k).Nonempty
  · obtain ⟨ω, hω, least⟩ := (rejected t k).exists_min_image t h
    have sub : rejected t k ⊆ univ.filter (fun ν => t ω ≤ t ν) := by
      intro ν hν
      exact mem_filter.mpr ⟨mem_univ ν, least ν hν⟩
    exact (card_le_card sub).trans (mem_filter.mp hω).2
  · have empty : rejected t k = ∅ := not_nonempty_iff_eq_empty.mp h
    rw [empty]
    exact Nat.zero_le k

end CladeUncertainty
