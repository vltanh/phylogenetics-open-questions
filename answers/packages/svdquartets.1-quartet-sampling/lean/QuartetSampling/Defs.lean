import Mathlib

namespace QuartetSampling
open Finset

abbrev Taxon (k : ℕ) := Fin k × Fin 3

/-- The leaves of the ith pendant rooted triple. -/
def triple {k : ℕ} (i : Fin k) : Finset (Taxon k) :=
  Finset.univ.map ⟨fun j => (i,j), fun _ _ h => (Prod.mk.inj h).2⟩

/-- A quartet is a four-element taxon set. -/
def quartets (k : ℕ) : Finset (Finset (Taxon k)) := Finset.univ.powersetCard 4

/-- Queries that can distinguish the resolution inside a pendant triple. -/
def witnesses {k : ℕ} (i : Fin k) : Finset (Finset (Taxon k)) :=
  (quartets k).filter (triple i ⊆ ·)

/-- The topology inside each pendant triple is specified by its singleton leaf. -/
abbrev Configuration (k : ℕ) := Fin k → Fin 3

/-- A clade split displays the ordered pairing ab|cd, in either orientation. -/
def Separates {α : Type*} [DecidableEq α] (s : Finset α) (a b c d : α) : Prop :=
  (a ∈ s ∧ b ∈ s ∧ c ∉ s ∧ d ∉ s) ∨
  (c ∈ s ∧ d ∈ s ∧ a ∉ s ∧ b ∉ s)

/-- The variable cherry of a pendant rooted triple. -/
def cherry {k : ℕ} (cfg : Configuration k) (i : Fin k) : Finset (Taxon k) :=
  (triple i).erase (i, cfg i)

/-- The fixed clades of the rooted caterpillar backbone, including all pendant triples. -/
def backbone (k : ℕ) : Finset (Finset (Taxon k)) :=
  (Finset.univ.image fun i : Fin k => triple i) ∪
  (Finset.univ.image fun i : Fin k => Finset.univ.filter fun x : Taxon k => x.1 ≤ i)

/-- All nontrivial clades needed for the grafted rooted binary tree. -/
def clades {k : ℕ} (cfg : Configuration k) : Finset (Finset (Taxon k)) :=
  backbone k ∪ Finset.univ.image (cherry cfg)

def Displays {k : ℕ} (cfg : Configuration k) (a b c d : Taxon k) : Prop :=
  ∃ s ∈ clades cfg, Separates s a b c d

/-- The complete split observations on a quartet; no estimated sequence information is used. -/
def Observation {k : ℕ} (cfg : Configuration k) (q : Finset (Taxon k)) :
    Taxon k → Taxon k → Taxon k → Taxon k → Prop :=
  fun a b c d => a ∈ q ∧ b ∈ q ∧ c ∈ q ∧ d ∈ q ∧
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ Displays cfg a b c d

end QuartetSampling
