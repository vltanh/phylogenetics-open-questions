module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Data.Fintype.Sum

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace HaplotypeCuts

abbrev Bit := ZMod 2
abbrev Cut (V : Type*) := V → Bit
abbrev Haplotype (J : Type*) := J → Bool
abbrev Genotype (J : Type*) := J → Fin 3

/-- The heterozygous state is 2; homozygous states are 0 and 1. -/
def blend {J : Type*} (u v : Haplotype J) : Genotype J :=
  fun j => if u j = v j then (if u j then 1 else 0) else 2

def Nontrivial {E J : Type*} (g : E → Genotype J) : Prop :=
  ∀ e, ∃ j, g e j = 2

def Resolves {E V J : Type*} (g : E → Genotype J) (h : V → Haplotype J)
    (a b : E → V) : Prop := ∀ e, blend (h (a e)) (h (b e)) = g e

def ColumnBound {E J : Type*} [Fintype E] (g : E → Genotype J) (ℓ : ℕ) : Prop :=
  ∀ j, (Finset.univ.filter fun e => g e j = 2).card ≤ ℓ

def cutSize {E V : Type*} [Fintype E] (a b : E → V) (c : Cut V) : ℕ :=
  (Finset.univ.filter fun e => c (a e) ≠ c (b e)).card

def separatingCuts {E V : Type*} (a b : E → V) (C : Finset (Cut V)) (e : E) :=
  C.filter fun c => c (a e) ≠ c (b e)

/-- The cuts, together with the constant-one function, span all vertex functions.
This is the usual full cut-space certificate modulo complements. -/
def SpanningCuts {V : Type*} (C : Finset (Cut V)) : Prop :=
  Submodule.span Bit ((C : Set (Cut V)) ∪ {1}) = ⊤

/-- An explicit, independently checkable certificate. Its existence is a
separate graph-theoretic fact, not an assumption hidden in the definition of a haplotype. -/
structure CutCertificate {E V : Type*} [Fintype E] [Fintype V]
    (a b : E → V) (ℓ : ℕ) where
  cuts : Finset (Cut V)
  spanning : SpanningCuts cuts
  size : cuts.card + 1 ≤ Fintype.card V
  capacities : ∀ c ∈ cuts, cutSize a b c ≤ ℓ

end HaplotypeCuts
-- END SHARED DEFINITIONS

namespace HaplotypeCuts

-- BEGIN SHARED MATCHING DEFINITIONS
/-- Two actual genotype rows are compatible precisely when a common haplotype
can participate in resolving both rows. -/
def RowCompatible {J : Type*} (g₁ g₂ : Genotype J) : Prop :=
  ∃ u v w : Haplotype J, blend u v = g₁ ∧ blend u w = g₂
-- END SHARED MATCHING DEFINITIONS

end HaplotypeCuts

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
  sorry

theorem used_resolution_approximation {E V W J : Type*}
    [Fintype E] [Fintype V] [Fintype W] [DecidableEq W] [Nonempty W]
    {g : E → Genotype J} {h₁ : V → Haplotype J} {h₂ : W → Haplotype J}
    {a₁ b₁ : E → V} {a₂ b₂ : E → W} {ℓ : ℕ}
    (_res₁ : Resolves g h₁ a₁ b₁) (res₂ : Resolves g h₂ a₂ b₂)
    (nt : Nontrivial g) (hg : Function.Injective g) (hh₂ : Function.Injective h₂)
    (bound : ColumnBound g ℓ)
    (used : ∀ v, (∃ e, a₁ e = v) ∨ (∃ e, b₁ e = v)) :
    Fintype.card V < (ℓ + 1) * Fintype.card W := by
  sorry

theorem cut_basis_density {E V : Type*} [Fintype E] [DecidableEq V]
    (a b : E → V) {C : Finset (Cut V)} (hc : SpanningCuts C)
    (hn : ∀ e, a e ≠ b e)
    (hi : ∀ e f, (a e = a f ∧ b e = b f) ∨ (a e = b f ∧ b e = a f) → e = f) :
    2 * Fintype.card E ≤ (∑ c ∈ C, cutSize a b c) + C.card := by
  sorry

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
  sorry

end HaplotypeCutsChallenge
