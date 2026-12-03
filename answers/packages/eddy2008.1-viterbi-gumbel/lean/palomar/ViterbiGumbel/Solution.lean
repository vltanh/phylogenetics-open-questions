import ViterbiGumbel.Defs

set_option autoImplicit false

namespace ViterbiGumbelChallenge

open ViterbiGumbel

open scoped BigOperators
open Filter

theorem one_domain_reduction {L : ℕ} (hL : 0 < L)
    (q : ℝ) (hq : hitMode q) (W : Interval L → ℝ)
    (hW : ∀ I, 0 ≤ W I) (hsmall : repeatFactor L q * oneDomainMax q W ≤ 1) :
    viterbiOdds q W = layoutFactor L q * oneDomainMax q W := by
  sorry

theorem segment_max_limit {A : Type} [Fintype A] (r Y : A → ℝ)
    (hr : ∀ a, 0 ≤ r a) (hrs : ∑ a : A, r a = 1)
    (hn : nonlattice r Y) (hm : ∑ a : A, r a * Y a < 0)
    (α : ℝ) (hα : 0 < α) (ht : ∑ a : A, r a * Real.exp (α * Y a) = 1)
    (least : ℕ) (hleast : 0 < least) (most : ℕ → ℕ)
    (hmost : Tendsto (fun L => (most L : ℝ) / Real.log (L : ℝ)) atTop atTop)
    (d : ℕ → ℝ) (hd : ∃ C : ℝ, ∀ᶠ L in atTop, |d L| ≤ C / (L : ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ,
      Tendsto (fun L => productProbability (L := L) r (fun word =>
        segmentMax Y (d L) least (most L) word ≤ Real.log (L : ℝ) / α + x))
        atTop (𝓝 (gumbelCDF α K x)) := by
  sorry

theorem multiplier_properties (α : ℝ) (hα : 1 < α) :
    0 < rho α ∧ rho α < 1 ∧
      nonlattice nullLetter (fun a => Real.log (multiplier α a)) ∧
      (∑ a : Fin 3, nullLetter a * Real.rpow (multiplier α a) α) = 1 := by
  sorry

theorem nonunit_viterbi_gumbel (α : ℝ) (hα : 1 < α) (q : ℝ) (hq : hitMode q)
    (informative : Bool) (N : ℕ → ℕ) (hN : ∀ᶠ L in atTop, 2 ≤ N L)
    (hsmall : informative = true ∨
      Tendsto (fun L => (N L : ℝ) / (L : ℝ)) atTop (𝓝 0)) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ,
      Tendsto (fun L => productProbability (L := L) nullLetter (fun word =>
        viterbiOdds q (paddedViterbiDomain α informative (N L) word) ≤
          layoutFactor L q * fragmentWeight (N L) * insertionFactor α *
            Real.exp (Real.log (L : ℝ) / α + x)))
        atTop (𝓝 (gumbelCDF α K x)) := by
  sorry

theorem background_insert_gumbel (α : ℝ) (hα : 1 < α) (q : ℝ) (hq : hitMode q)
    (N : ℕ → ℕ) (hN : Tendsto (fun L => (N L : ℝ) / Real.log (L : ℝ)) atTop atTop) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ,
      Tendsto (fun L => productProbability (L := L) (homogeneousNull α) (fun word =>
        viterbiOdds q (backgroundInsertDomain α (N L) word) ≤
          (layoutFactor L q * fragmentWeight (N L) / homogeneousLoop α) *
            Real.exp (Real.log (L : ℝ) / α + x)))
        atTop (𝓝 (gumbelCDF α K x)) := by
  sorry

theorem ungapped_viterbi_gumbel {A : Type} [Fintype A]
    (r Q : A → ℝ) (hr : ∀ a, 0 < r a) (hQ : ∀ a, 0 < Q a)
    (hrs : ∑ a : A, r a = 1) (hQs : ∑ a : A, Q a = 1) (hne : Q ≠ r)
    (hn : nonlattice r (fun a => Real.log (Q a / r a)))
    (q : ℝ) (hq : hitMode q) (N : ℕ → ℕ)
    (hN : Tendsto (fun L => (N L : ℝ) / Real.log (L : ℝ)) atTop atTop) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ,
      Tendsto (fun L => productProbability (L := L) r (fun word =>
        viterbiOdds q (ungappedViterbiDomain r Q (N L) word) ≤
          layoutFactor L q * fragmentWeight (N L) * Real.exp (Real.log (L : ℝ) + x)))
        atTop (𝓝 (gumbelCDF 1 K x)) := by
  sorry

end ViterbiGumbelChallenge
