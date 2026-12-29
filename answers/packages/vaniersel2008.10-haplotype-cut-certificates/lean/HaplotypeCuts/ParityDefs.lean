module

public import HaplotypeCuts.PhaseDefs
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace HaplotypeCuts

variable {J : Type*}

/-- If a fixed allele is one side of a missing gamete, every opposite
entry in that row is fixed as well. The bit records disagreement. -/
def Allowed (S : Finset (Genotype J)) (i j : J) (r : Bool) : Prop :=
  ∃ a b : Bool, (a == b) = r ∧ ∀ h ∈ S,
    (h i = fixed a → h j = fixed (!b)) ∧ (h j = fixed b → h i = fixed (!a))

instance (S : Finset (Genotype J)) (i j : J) (r : Bool) : Decidable (Allowed S i j r) := by
  unfold Allowed
  infer_instance

/-- Impose the triangle identity for every row ambiguous at all three sites. -/
def Passes (S : Finset (Genotype J)) (i j : J) (r : Bool) : Prop :=
  Allowed S i j r ∧ ∀ h ∈ S, h i = 2 → h j = 2 → ∀ k, h k = 2 →
    ∃ s t : Bool, Allowed S i k s ∧ Allowed S j k t ∧ (s != t) = r

instance [Fintype J] (S : Finset (Genotype J)) (i j : J) (r : Bool) :
    Decidable (Passes S i j r) := by
  unfold Passes
  infer_instance

/-- Orient the first ambiguous site to zero. -/
def phasePattern [Fintype J] [LinearOrder J] (S : Finset (Genotype J)) (g : Genotype J) :
    Haplotype J :=
  let sites := Finset.univ.filter fun j => g j = 2
  fun j => if g j = 2 then
      if h : sites.Nonempty then decide (Passes S (sites.min' h) j true) else false
    else decide (g j = 1)

/-- Store the one-sites so that table lookups reuse computed phases. -/
@[noinline] def bitsAt [DecidableEq J] (T : Finset J) : Haplotype J :=
  fun i => decide (i ∈ T)

@[noinline] def phasePair [Fintype J] [LinearOrder J] (S : Finset (Genotype J)) (g : Genotype J) :=
  let sites := Finset.univ.filter fun j => phasePattern S g j
  let a := bitsAt sites
  (a, otherHaplotype g a)

def reference [Fintype J] [LinearOrder J] (S : Finset (Genotype J)) (g : Genotype J) :=
  (phasePair S g).1

def support [Fintype J] [LinearOrder J] (S : Finset (Genotype J)) :=
  let pairs := S.image (phasePair S)
  pairs.image Prod.fst ∪ pairs.image Prod.snd

end HaplotypeCuts
