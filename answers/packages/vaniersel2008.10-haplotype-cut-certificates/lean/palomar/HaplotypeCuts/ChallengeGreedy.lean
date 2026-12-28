module

public import HaplotypeCuts.ChallengeDefs
public import Mathlib.Data.Finset.Max

@[expose] public section

/-
Keep the executable definitions in a separate independent module. Lean caches
extracted auxiliary proofs only within a module; matching the library boundary
keeps the elaborated Fin 3 numeral proofs identical for strict Comparator checks.
No proof-library module is imported here.
-/

namespace HaplotypeCuts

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
