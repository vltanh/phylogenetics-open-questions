module

public import HaplotypeCuts.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace HaplotypeCuts

variable {J : Type*}

def Covers (S : Finset (Genotype J)) (P : Finset (Haplotype J)) : Prop :=
  ∀ g ∈ S, ∃ u ∈ P, ∃ v ∈ P, blend u v = g

def Sparse (S : Finset (Genotype J)) (k : ℕ) : Prop :=
  ∀ i, (S.filter fun g => g i = 2).card ≤ k

def Missing (P : Finset (Haplotype J)) (i j : J) : Prop :=
  ∃ a b, ∀ u ∈ P, u i = a → u j ≠ b

def Perfect (P : Finset (Haplotype J)) : Prop := ∀ i j, Missing P i j

def fixed (c : Bool) : Fin 3 := if c then 1 else 0

/-- A pendant column has a single ambiguous row and a common allele elsewhere. -/
def Pendant (S : Finset (Genotype J)) (g : Genotype J) (i : J) (c : Bool) : Prop :=
  g ∈ S ∧ g i = 2 ∧ ∀ h ∈ S, h ≠ g → h i = fixed c

def Reduced (S : Finset (Genotype J)) : Prop := ∀ g i c, ¬ Pendant S g i c

/-- Both endpoints belong to a common perfect family. A true demand charges both,
and a false demand charges either one, oriented first. -/
def Pays (S : Finset (Genotype J)) (d : Genotype J → Bool)
    (H : Finset (Haplotype J)) : Prop :=
  ∃ P, Perfect P ∧ ∀ g ∈ S, ∃ u ∈ P, ∃ v ∈ P,
    blend u v = g ∧ u ∈ H ∧ (d g → v ∈ H)

def Affordable (S : Finset (Genotype J)) (d : Genotype J → Bool) (p : ℕ) : Prop :=
  ∃ H, Pays S d H ∧ H.card ≤ p

variable [Fintype J] [DecidableEq J]

def strip (S : Finset (Genotype J)) (g : Genotype J) (i : J) (c : Bool) :=
  insert (Function.update g i (fixed c)) (S.erase g)

def relax (S : Finset (Genotype J)) (d : Genotype J → Bool) (g : Genotype J) :=
  fun f => d f && decide (f ∈ S.erase g)

def activeSites (S : Finset (Genotype J)) : Finset J :=
  Finset.univ.filter fun i => ∃ g ∈ S, g i = 2

/-- Ordinary minimum perfect phylogeny haplotyping in the four-gamete model. -/
def MPPH (S : Finset (Genotype J)) (p : ℕ) : Prop :=
  ∃ H, Perfect H ∧ Covers S H ∧ H.card ≤ p

end HaplotypeCuts
