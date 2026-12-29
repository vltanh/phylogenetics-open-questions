module

public import BlobAmplification.Defs

@[expose] public section

namespace BlobAmplification

variable {α : Type*} [DecidableEq α]

open Finset

variable {β : Type*} [DecidableEq β]

/-- Pairs drawn from distinct branches incident to one endpoint. -/
def branchPairs (L : Finset α) (g : α → β) :=
  (L.powersetCard 2).filter fun q => (q.image g).card = 2

def bridgeRows (L R : Finset α) (g : α → β) :=
  (branchPairs L g ×ˢ branchPairs R g).image fun p => p.1 ∪ p.2

/-- Unresolved rows using three different branches at one endpoint. -/
def spread (L R : Finset α) (g : α → β) (B : Finset (Finset α)) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, ∀ d ∈ R,
    g a ≠ g b → g a ≠ g c → g b ≠ g c → ({a,b,c,d} : Finset α) ∈ B

end BlobAmplification
