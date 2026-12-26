import HorizontalHybrid.Defs

open HorizontalHybrid

namespace HorizontalHybridChallenge

theorem admissible_iff_screen (G : Network) (hG : IsSimpleBinaryCactus G) (e : Edge G) :
    AdmissibleRoot G e ↔ Screen G e := by
  sorry

theorem physical_hybrid_zero (G : Network) (f : OrdinaryEdge G → ℝ)
    (e : Edge G) (he : e ∈ G.hybrid) : physicalLengths G f e = 0 := by
  simp [physicalLengths, he]

theorem physical_grid_counts (m r s b : ℕ) :
    Fintype.card ((Fin m → Fin s) × (Fin r → Fin b)) = s ^ m * b ^ r ∧
    Fintype.card ((Fin (m + 2 * r) → Fin s) × (Fin r → Fin b)) =
      s ^ (m + 2 * r) * b ^ r := by
  sorry

theorem grid_error {T : Type*} [Fintype T] [Nonempty T]
    {K M mmax rmax : ℕ} {a L δℓ δγ : ℝ}
    (model : ComponentModels T K M a L) (c : QuartetTable K)
    (hc : IsCF K c) (ha : 0 < a) (haL : a ≤ L)
    (hm : ∀ t, model.m t ≤ mmax) (hr : ∀ t, model.r t ≤ rmax)
    (hδℓ : 0 ≤ δℓ) (hδγ : 0 ≤ δγ)
    (S B : Finset ℝ) (hS : Covers S a L δℓ) (hB : Covers B 0 1 δγ) :
    ∃ (t₀ t₁ : T) (x₀ : Parameters (model.m t₀) (model.r t₀))
        (x₁ : Parameters (model.m t₁) (model.r t₁)),
      InBox a L x₀ ∧ OnGrid S B x₁ ∧
      (∀ (t : T) (y : Parameters (model.m t) (model.r t)), InBox a L y →
        deviance K c ((model.law t₀).cf x₀) ≤ deviance K c ((model.law t).cf y)) ∧
      (∀ (t : T) (y : Parameters (model.m t) (model.r t)), OnGrid S B y →
        deviance K c ((model.law t₁).cf x₁) ≤ deviance K c ((model.law t).cf y)) ∧
      0 ≤ deviance K c ((model.law t₁).cf x₁) - deviance K c ((model.law t₀).cf x₀) ∧
      deviance K c ((model.law t₁).cf x₁) - deviance K c ((model.law t₀).cf x₀) ≤
        300 * (K : ℝ) * Real.exp (6 * (M : ℝ) * L) *
          (6 * (mmax : ℝ) * δℓ + 4 * (rmax : ℝ) * δγ) := by
  sorry

end HorizontalHybridChallenge
