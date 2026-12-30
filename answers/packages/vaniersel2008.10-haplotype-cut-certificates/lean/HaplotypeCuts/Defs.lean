module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.LinearAlgebra.Span.Basic

@[expose] public section

namespace HaplotypeCuts

abbrev Bit := ZMod 2
abbrev Cut (V : Type*) := V → Bit
abbrev Haplotype (J : Type*) := J → Bool
abbrev Genotype (J : Type*) := J → Fin 3

/-- The heterozygous state is 2. Homozygous states are 0 and 1. -/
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

/-- A spanning family of bounded cuts with a cardinality certificate. -/
structure CutCertificate {E V : Type*} [Fintype E] [Fintype V]
    (a b : E → V) (ℓ : ℕ) where
  cuts : Finset (Cut V)
  spanning : SpanningCuts cuts
  size : cuts.card + 1 ≤ Fintype.card V
  capacities : ∀ c ∈ cuts, cutSize a b c ≤ ℓ

def otherHaplotype {J : Type*} (g : Genotype J) (h : Haplotype J) : Haplotype J :=
  fun j => if g j = 2 then !h j else h j

section
variable {E V : Type*} [Fintype E]

def smallCuts (a b : E → V) (ℓ : ℕ) : Set (Cut V) :=
  {c | cutSize a b c ≤ ℓ}

def smallCutSpan (a b : E → V) (ℓ : ℕ) : Submodule Bit (Cut V) :=
  Submodule.span Bit (smallCuts a b ℓ)

end

end HaplotypeCuts
