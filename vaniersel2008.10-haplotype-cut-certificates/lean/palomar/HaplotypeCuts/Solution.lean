module

public import HaplotypeCuts.Greedy

@[expose] public section

namespace HaplotypeCutsChallenge

open HaplotypeCuts
open scoped BigOperators

theorem general_lbsha {E V J : Type*} [Fintype E] [Fintype V]
    [DecidableEq V] [Nonempty V]
    {g : E → Genotype J} {h : V → Haplotype J} {a b : E → V} {ℓ : ℕ}
    (res : Resolves g h a b) (nt : Nontrivial g)
    (hg : Function.Injective g) (hh : Function.Injective h)
    (bound : ColumnBound g ℓ) :
    2 * Fintype.card E ≤ (ℓ + 1) * (Fintype.card V - 1) := by
  exact HaplotypeCuts.general_lbsha res nt hg hh bound

theorem used_resolution_approximation {E V W J : Type*}
    [Fintype E] [Fintype V] [Fintype W] [DecidableEq W] [Nonempty W]
    {g : E → Genotype J} {h₁ : V → Haplotype J} {h₂ : W → Haplotype J}
    {a₁ b₁ : E → V} {a₂ b₂ : E → W} {ℓ : ℕ}
    (_res₁ : Resolves g h₁ a₁ b₁) (res₂ : Resolves g h₂ a₂ b₂)
    (nt : Nontrivial g) (hg : Function.Injective g) (hh₂ : Function.Injective h₂)
    (bound : ColumnBound g ℓ)
    (used : ∀ v, (∃ e, a₁ e = v) ∨ (∃ e, b₁ e = v)) :
    Fintype.card V < (ℓ + 1) * Fintype.card W := by
  exact HaplotypeCuts.used_resolution_approximation _res₁ res₂ nt hg hh₂ bound used

theorem cut_basis_density {E V : Type*} [Fintype E] [DecidableEq V]
    (a b : E → V) {C : Finset (Cut V)} (hc : SpanningCuts C)
    (hn : ∀ e, a e ≠ b e)
    (hi : ∀ e f, (a e = a f ∧ b e = b f) ∨ (a e = b f ∧ b e = a f) → e = f) :
    2 * Fintype.card E ≤ (∑ c ∈ C, cutSize a b c) + C.card := by
  exact HaplotypeCuts.cut_basis_density a b hc hn hi

theorem matching_resolution_approximation {P U V W J : Type*}
    [Fintype P] [Fintype U] [Fintype V] [Fintype W]
    [DecidableEq W] [Nonempty W]
    {g : P ⊕ (P ⊕ U) → Genotype J}
    {h₁ : V → Haplotype J} {h₂ : W → Haplotype J}
    {a₁ b₁ : P ⊕ (P ⊕ U) → V} {a₂ b₂ : P ⊕ (P ⊕ U) → W} {ell : Nat}
    (_res₁ : Resolves g h₁ a₁ b₁) (res₂ : Resolves g h₂ a₂ b₂)
    (nt : Nontrivial g) (hg : Function.Injective g) (hh₂ : Function.Injective h₂)
    (bound : ColumnBound g ell)
    (shared : ∀ p, a₁ (Sum.inl p) = a₁ (Sum.inr (Sum.inl p)))
    (used : ∀ v, (∃ e, a₁ e = v) ∨ (∃ e, b₁ e = v))
    (unmatched : ∀ u v, u ≠ v →
      ¬ RowCompatible (g (Sum.inr (Sum.inr u))) (g (Sum.inr (Sum.inr v)))) :
    4 * Fintype.card V < (3 * ell + 4) * Fintype.card W := by
  exact HaplotypeCuts.matching_resolution_approximation
    _res₁ res₂ nt hg hh₂ bound shared used unmatched

theorem greedy_correct {E J : Type*} [LinearOrder E] [Fintype J]
    (g : E → Genotype J) (S : Finset E) : GreedyCorrect g S (greedy g S) := by
  exact HaplotypeCuts.greedy_correct g S

theorem greedy_resolution_approximation {E W J : Type*}
    [Fintype E] [LinearOrder E] [Fintype J] [Fintype W] [DecidableEq W] [Nonempty W]
    {g : E → Genotype J} {h : W → Haplotype J} {a b : E → W} {ell : Nat}
    (res : Resolves g h a b) (nt : Nontrivial g)
    (hg : Function.Injective g) (hh : Function.Injective h) (bound : ColumnBound g ell) :
    4 * (greedy g Finset.univ).haplotypes.card < (3 * ell + 4) * Fintype.card W := by
  exact HaplotypeCuts.greedy_resolution_approximation res nt hg hh bound

end HaplotypeCutsChallenge
