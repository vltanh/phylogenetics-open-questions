module

public import HaplotypeCuts.BasisExistence
public import HaplotypeCuts.Haplotypes

@[expose] public section

namespace HaplotypeCuts

/-- The general LB_sha bound: no compatibility-clique assumption. -/
theorem general_lbsha {E V J : Type*} [Fintype E] [Fintype V]
    [DecidableEq V] [Nonempty V]
    {g : E → Genotype J} {h : V → Haplotype J} {a b : E → V} {ℓ : ℕ}
    (res : Resolves g h a b) (nt : Nontrivial g)
    (hg : Function.Injective g) (hh : Function.Injective h)
    (bound : ColumnBound g ℓ) :
    2 * Fintype.card E ≤ (ℓ + 1) * (Fintype.card V - 1) := by
  obtain ⟨cert⟩ := cutCertificate_exists a b ℓ (coordinate_small_separation res hh bound)
  exact haplotype_certificate_lower_bound res nt hg cert

/-- Compare any used resolution with any other distinct-haplotype resolution.
In particular the latter may be optimal; no optimization oracle is assumed. -/
theorem used_resolution_approximation {E V W J : Type*}
    [Fintype E] [Fintype V] [Fintype W] [DecidableEq W] [Nonempty W]
    {g : E → Genotype J} {h₁ : V → Haplotype J} {h₂ : W → Haplotype J}
    {a₁ b₁ : E → V} {a₂ b₂ : E → W} {ℓ : ℕ}
    (_res₁ : Resolves g h₁ a₁ b₁) (res₂ : Resolves g h₂ a₂ b₂)
    (nt : Nontrivial g) (hg : Function.Injective g) (hh₂ : Function.Injective h₂)
    (bound : ColumnBound g ℓ)
    (used : ∀ v, (∃ e, a₁ e = v) ∨ (∃ e, b₁ e = v)) :
    Fintype.card V < (ℓ + 1) * Fintype.card W := by
  exact approximation_arithmetic (used_haplotypes_bound a₁ b₁ used)
    (general_lbsha res₂ nt hg hh₂ bound) Fintype.card_pos

end HaplotypeCuts
