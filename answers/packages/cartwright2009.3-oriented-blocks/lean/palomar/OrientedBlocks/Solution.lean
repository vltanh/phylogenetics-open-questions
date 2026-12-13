import OrientedBlocks.Challenge


open scoped BigOperators

namespace OrientedBlocksSolution

open OrientedBlocks

theorem pulley {S : Type} [Countable S] (π : S → ℝ) (K : ℝ → S → S → ℝ)
    (hπ : (∀ x, 0 ≤ π x) ∧ Summable π ∧ (∑' x, π x) = 1)
    (hnonneg : ∀ t : ℝ, 0 ≤ t → ∀ x y, 0 ≤ K t x y)
    (hstoch : ∀ t : ℝ, 0 ≤ t → ∀ x, Summable (K t x) ∧ (∑' y, K t x y) = 1)
    (hrev : ∀ t : ℝ, 0 ≤ t → ∀ x y, π x * K t x y = π y * K t y x)
    (hsem : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → ∀ x y,
      (∑' a, K t x a * K s a y) = K (t + s) x y)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (x y : S) :
    (∑' a, π a * K t a x * K s a y) = π x * K (t + s) x y := by
  sorry

theorem length_pgf {σ : Type} [Fintype σ] (count : Mass) (hc : probabilityMass count)
    (b : Parameters) (hb : valid b) (em : Emissions σ) (he : validEmissions em)
    (z w : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    observedPgf count b em z w = lengthPgf count b z w := by
  sorry

theorem cancel_insertion (b : Parameters) (hb : valid b)
    (z w : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    crossRatio b z w - 1 =
      odds (b.p 0) * odds (b.p 1) *
        (pgf b.deletion (z * w) - pgf b.deletion z * pgf b.deletion w) /
      ((1 + odds (b.p 0) * pgf b.deletion z) * (1 + odds (b.p 1) * pgf b.deletion w)) := by
  sorry

theorem unequal_branch_identifiability (count : Mass) (hc : probabilityMass count)
    (hcount : ∃ n > 0, 0 < count n) (b c : Parameters) (hb : valid b) (hc' : valid c)
    (hm : ∃ m, minSupport b.deletion m ∧ nonGeometric b.deletion m)
    (hm' : ∃ m, minSupport c.deletion m ∧ nonGeometric c.deletion m)
    (hne : b.p 0 ≠ b.p 1) (hne' : c.p 0 ≠ c.p 1)
    (heq : sameLengthPgf count b c) : b = c := by
  sorry

theorem support_separated_identifiability (count : Mass) (hc : probabilityMass count)
    (hcount : ∃ n > 0, 0 < count n) (b c : Parameters) (hb : valid b) (hc' : valid c)
    (J : ℕ) (hJ : 1 ≤ J) (hsep : separated b J) (hsep' : separated c J)
    (heq : sameLengthPgf count b c) : b = c := by
  sorry

theorem recover_fraction (b : Parameters) (t : Fin 2 → ℝ) (δ «λ» : ℝ)
    (ht : ∀ i, 0 < t i) (hδ : 0 < δ) («hλ» : 0 < «λ») (hclock : clocks b t δ «λ») :
    fraction b = t 0 / (t 0 + t 1) ∧
    ∀ i : Fin 2, Real.log (1 - b.u i) / Real.log (b.p i) = «λ» / δ := by
  sorry

theorem minimal_pair_mixture {σ : Type} [Fintype σ] [DecidableEq σ]
    (count : Mass) (hc : probabilityMass count) (hcount : ∃ n > 0, 0 < count n)
    (b : Parameters) (hb : valid b) (em : Emissions σ) (he : validEmissions em)
    (m : ℕ) (hm : minSupport b.deletion m) (x y : σ) :
    0 < sharedMass count b m ∧
    firstLetters count b em m x y =
      sharedMass count b m * em.shared x y +
      (lengthAtom count b em m m - sharedMass count b m) * em.letter x * em.letter y := by
  sorry

theorem phased_forward {σ : Type} [Fintype σ] (q : ℝ) (hq : 0 < q ∧ q < 1)
    (b : Parameters) (hb : valid b) (em : Emissions σ) (he : validEmissions em) :
    ∃ A B C : WordPair σ → ℝ, phased q b em A B C ∧
      ∀ w, likelihood (geometricCount q) b em w = (1 - q) * A w := by
  sorry

end OrientedBlocksSolution
