import HaplotypeRounding.Challenge

namespace HaplotypeRoundingSolution
open HaplotypeRounding
open scoped BigOperators

variable {m : ℕ}

theorem complement_matching (g : Genotype m) (h : (het g).Nonempty) :
    (pairs g).card = 2 ^ ((het g).card - 1) ∧
    (∀ e ∈ pairs g, e.1 ≠ e.2) ∧
    ∀ e ∈ pairs g, ∀ f ∈ pairs g, e ≠ f → disjointEnds e f := by
  sorry

theorem row_failure_bound (g : Genotype m) (x : Haplotype m → ℝ)
    (y : Pair m → ℝ) (h : (het g).Nonempty) (M : ℕ) (hM : (pairs g).card ≤ M)
    (hX : ∀ u, 0 ≤ x u ∧ x u ≤ 1) (hRow : rowCertificate g x y)
    (a : ℝ) (ha : 1 ≤ a) :
    (a ≤ M →
      noPair g (scale a x) ≤ (1 - (a / (M : ℝ))^2)^M ∧
      noEndpoint g (scale a x) ≤ (1 - a / (M : ℝ))^(2*M)) ∧
    (M ≤ a → noPair g (scale a x) = 0 ∧ noEndpoint g (scale a x) = 0) := by
  sorry

theorem conditional_repair (G : Finset (Genotype m)) (x : Haplotype m → ℝ)
    (y : Genotype m → Pair m → ℝ) (hx : lpCertificate G x y)
    (a : ℝ) (ha : 1 ≤ a) :
    ∃ H, feasible G H ∧ (H.card : ℝ) ≤ expectedPot G (scale a x) := by
  sorry

theorem combined_bound (G : Finset (Genotype m)) (k ell : ℕ)
    (hRow : rowBound G k) (hCol : colBound G ell) (hell : 1 ≤ ell)
    (x : Haplotype m → ℝ) (y : Genotype m → Pair m → ℝ)
    (hx : lpCertificate G x y)
    (hmin : ∀ x' y', lpCertificate G x' y' → mass x ≤ mass x')
    (Hstar : Finset (Haplotype m)) (hopt : isOptimum G Hstar)
    (a : ℝ) (ha : 1 ≤ a) :
    let t : ℝ := (forced G).card
    let n : ℝ := (nontrivial G).card
    let M := 2^(k-1)
    ∃ H, feasible G H ∧
      (H.card : ℝ) ≤ t + a * (mass x - t) + n * phi M a ∧
      (H.card : ℝ) ≤ (a + density ell * phi M a) * Hstar.card := by
  sorry

theorem hard_case_bound (G : Finset (Genotype m)) (hRow : rowBound G 4)
    (hCol : colBound G 3) (Hstar : Finset (Haplotype m)) (hOpt : isOptimum G Hstar) :
    ∃ H, feasible G H ∧
      (H.card : ℝ) ≤ (28906587241 : ℝ) / 8589934592 * Hstar.card := by
  sorry

theorem split_largest_group (G : Finset (Genotype m)) (ell : ℕ)
    (hCol : colBound G ell) (hn : ell + 1 < G.card) (i : Fin m)
    (has0 : ∃ g ∈ G, g i = 0) (has1 : ∃ g ∈ G, g i = 1) :
    (∀ C ⊆ G, compatible C → C ⊆ side G i false ∨ C ⊆ side G i true) ∧
    (side G i false).card < G.card ∧ (side G i true).card < G.card ∧
    measure ell (side G i false) + measure ell (side G i true) ≤ measure ell G := by
  sorry

theorem grouping_bound (G : Finset (Genotype m)) (ell T : ℕ)
    (hell : 1 ≤ ell) (hCol : colBound G ell) (hT : 1 ≤ T)
    (Hstar : Finset (Haplotype m)) (hOpt : isOptimum G Hstar) :
    (∃ P, descending G P T) ∧
    ∀ P, descending G P T → ∃ H, feasible G H ∧
      (H.card : ℝ) ≤ (forced G).card + (nontrivial G).card + P.card ∧
      (H.card : ℝ) ≤ groupRatio ell T * Hstar.card + (forced G).card := by
  sorry

end HaplotypeRoundingSolution
