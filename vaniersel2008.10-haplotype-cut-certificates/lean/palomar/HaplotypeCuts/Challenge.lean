module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Max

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

-- BEGIN SHARED GREEDY DEFINITIONS
/-- Coordinate test for a shared resolving haplotype. -/
def AlleleCompatible {J : Type*} (g f : Genotype J) : Prop :=
  ∀ j, g j = 2 ∨ f j = 2 ∨ g j = f j

instance {J : Type*} [Fintype J] (g f : Genotype J) :
    Decidable (AlleleCompatible g f) := inferInstanceAs (Decidable (∀ j,
      g j = 2 ∨ f j = 2 ∨ g j = f j))

def firstHaplotype {J : Type*} (g : Genotype J) : Haplotype J :=
  fun j => decide (g j = 1)

def otherHaplotype {J : Type*} (g : Genotype J) (h : Haplotype J) : Haplotype J :=
  fun j => if g j = 2 then !h j else h j

def commonHaplotype {J : Type*} (g f : Genotype J) : Haplotype J :=
  fun j => decide (g j = 1 ∨ f j = 1)

structure GreedyOutput (E J : Type*) where
  haplotypes : Finset (Haplotype J)
  unmatched : Finset E
  pairs : Nat

def GreedyOutput.addPair {E J : Type*} [Fintype J] (z : GreedyOutput E J)
    (g f : Genotype J) : GreedyOutput E J :=
  let h := commonHaplotype g f
  { haplotypes := insert h (insert (otherHaplotype g h)
      (insert (otherHaplotype f h) z.haplotypes))
    unmatched := z.unmatched
    pairs := z.pairs + 1 }

def GreedyOutput.addSingle {E J : Type*} [DecidableEq E] [Fintype J]
    (z : GreedyOutput E J) (e : E) (g : Genotype J) : GreedyOutput E J :=
  let h := firstHaplotype g
  { haplotypes := insert h (insert (otherHaplotype g h) z.haplotypes)
    unmatched := insert e z.unmatched
    pairs := z.pairs }

/-- Full correctness and the two cardinality invariants of the constructor. -/
def GreedyCorrect {E J : Type*} (g : E → Genotype J) (S : Finset E)
    (z : GreedyOutput E J) : Prop :=
  (∀ e ∈ S, ∃ u ∈ z.haplotypes, ∃ v ∈ z.haplotypes, blend u v = g e) ∧
  z.unmatched ⊆ S ∧
  (∀ e ∈ z.unmatched, ∀ f ∈ z.unmatched, e ≠ f → ¬ RowCompatible (g e) (g f)) ∧
  2 * z.pairs + z.unmatched.card = S.card ∧
  z.haplotypes.card + z.pairs ≤ 2 * S.card

/-- Greedy matching with canonical, explicit phasings. The smallest remaining
row is matched to the smallest compatible remaining partner, when one exists.
No search over the space of haplotypes is performed. -/
def greedy {E J : Type*} [LinearOrder E] [Fintype J]
    (g : E → Genotype J) (S : Finset E) : GreedyOutput E J :=
  if hs : S.Nonempty then
    let e := S.min' hs
    let T := (S.erase e).filter (fun f => AlleleCompatible (g e) (g f))
    if ht : T.Nonempty then
      let f := T.min' ht
      let z := greedy g ((S.erase e).erase f)
      z.addPair (g e) (g f)
    else
      let z := greedy g (S.erase e)
      z.addSingle e (g e)
  else
    { haplotypes := ∅, unmatched := ∅, pairs := 0 }
termination_by S.card
decreasing_by
  · exact lt_of_le_of_lt Finset.card_erase_le
      (Finset.card_erase_lt_of_mem (S.min'_mem hs))
  · exact Finset.card_erase_lt_of_mem (S.min'_mem hs)

-- END SHARED GREEDY DEFINITIONS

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

theorem greedy_correct {E J : Type*} [LinearOrder E] [Fintype J]
    (g : E → Genotype J) (S : Finset E) : GreedyCorrect g S (greedy g S) := by
  sorry

theorem greedy_resolution_approximation {E W J : Type*}
    [Fintype E] [LinearOrder E] [Fintype J] [Fintype W] [DecidableEq W] [Nonempty W]
    {g : E → Genotype J} {h : W → Haplotype J} {a b : E → W} {ell : Nat}
    (res : Resolves g h a b) (nt : Nontrivial g)
    (hg : Function.Injective g) (hh : Function.Injective h) (bound : ColumnBound g ell) :
    4 * (greedy g Finset.univ).haplotypes.card < (3 * ell + 4) * Fintype.card W := by
  sorry

end HaplotypeCutsChallenge
