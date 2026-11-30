import MPPHTwoApprox.Main

namespace MPPHTwoApproxChallenge
open MPPHTwoApprox
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {ι κ : Type*} [Fintype κ]
variable {G : Finset (Genotype ι)} {R : Finset (Genotype κ)}
variable {spec : ι → ColSpec κ} {rep : κ → ι} {twist : κ → Bool}

/-- Proposition 2.1: exact feasible-budget equivalence. Complete source-reviewed proof draft. -/
theorem reduction_budget_iff (c : ColumnReduction G R spec rep twist) (h : ℕ) :
    (∃ H : Finset (Haplotype ι), Valid G H ∧ H.card ≤ h) ↔
      (∃ H : Finset (Haplotype κ), Valid R H ∧ H.card ≤ h) := by
  exact MPPHTwoApprox.reduction_budget_iff c h

/-- Proposition 2.1: cardinality-preserving expansion. Complete source-reviewed proof draft. -/
theorem card_expand (c : ColumnReduction G R spec rep twist)
    (H : Finset (Haplotype κ)) : (H.image (expandH spec)).card = H.card := by
  exact MPPHTwoApprox.card_expand c H

/-- Lemma 3.1: compatible row bound. Complete source-reviewed proof draft. -/
theorem compatible_row_bound {ι : Type*} [Fintype ι]
    (H : Finset (Haplotype ι)) (hc : Compatible H) :
    H.card ≤ Fintype.card ι + 1 := by
  exact MPPHTwoApprox.compatible_row_bound H hc

/-- Lemma 3.2: laminar family bound. Complete source-reviewed proof draft. -/
theorem laminar_card {α : Type*} (U : Finset α) (hU : U.Nonempty)
    (F : Finset (Finset α))
    (hsub : ∀ A ∈ F, A.Nonempty ∧ A ⊆ U) (hlam : Laminar F) :
    F.card + 1 ≤ 2 * U.card := by
  exact MPPHTwoApprox.laminar_card U hU F hsub hlam

/-- Theorem 3.3: reduced column bound. Complete source-reviewed proof draft. -/
theorem reduced_column_bound {ι : Type*} [Fintype ι]
    (G : Finset (Genotype ι)) (H : Finset (Haplotype ι))
    (hr : Reduced G) (hv : Valid G H) (hh : 2 ≤ H.card) :
    Fintype.card ι + 3 ≤ 2 * H.card := by
  exact MPPHTwoApprox.reduced_column_bound G H hr hv hh

/-- Theorem 4.1: 2 OPT minus 2 guarantee. Complete source-reviewed proof draft. -/
theorem approximation_guarantee
    (c : ColumnReduction G R spec rep twist) (hr : Reduced R)
    {Hout : Finset (Haplotype κ)} (hout : Valid R Hout)
    {Hstar : Finset (Haplotype ι)} (hstar : Valid G Hstar)
    (hstar2 : 2 ≤ Hstar.card) :
    Valid G (Hout.image (expandH spec)) ∧
      (Hout.image (expandH spec)).card ≤ 2 * Hstar.card - 2 := by
  exact MPPHTwoApprox.approximation_guarantee c hr hout hstar hstar2

/-- Theorem 4.1: optimum-one case. Complete source-reviewed proof draft. -/
theorem one_haplotype_exact
    (c : ColumnReduction G R spec rep twist) (hr : Reduced R)
    (hG : G.Nonempty)
    {Hout : Finset (Haplotype κ)} (hout : Valid R Hout)
    {Hstar : Finset (Haplotype ι)} (hstar : Valid G Hstar)
    (hstar1 : Hstar.card = 1) :
    Valid G (Hout.image (expandH spec)) ∧
      (Hout.image (expandH spec)).card = 1 := by
  exact MPPHTwoApprox.one_haplotype_exact c hr hG hout hstar hstar1

/-- Theorem 4.1: factor-two guarantee. Complete source-reviewed proof draft. -/
theorem two_approximation
    (c : ColumnReduction G R spec rep twist) (hr : Reduced R)
    (hG : G.Nonempty)
    {Hout : Finset (Haplotype κ)} (hout : Valid R Hout)
    {Hstar : Finset (Haplotype ι)} (hstar : Valid G Hstar) :
    Valid G (Hout.image (expandH spec)) ∧
      (Hout.image (expandH spec)).card ≤ 2 * Hstar.card := by
  exact MPPHTwoApprox.two_approximation c hr hG hout hstar

/-- Proposition 4.2: actual genotype pair count. Complete source-reviewed proof draft. -/
theorem genotype_card_le_square {H : Finset (Haplotype ι)}
    (hH : Resolves G H) : G.card ≤ H.card ^ 2 := by
  exact MPPHTwoApprox.genotype_card_le_square hH

/-- Corollary 4.3: cubic kernel size bounds. Complete source-reviewed proof draft. -/
theorem kernel_bounds {ι : Type*} [Fintype ι]
    {G : Finset (Genotype ι)} {H : Finset (Haplotype ι)} {h : ℕ}
    (hr : Reduced G) (hv : Valid G H) (hbudget : H.card ≤ h) (hh : 2 ≤ h) :
    G.card ≤ h ^ 2 ∧ Fintype.card ι ≤ 2 * h - 3 ∧
      G.card * Fintype.card ι ≤ h ^ 2 * (2 * h - 3) := by
  exact MPPHTwoApprox.kernel_bounds hr hv hbudget hh

end
end MPPHTwoApproxChallenge
