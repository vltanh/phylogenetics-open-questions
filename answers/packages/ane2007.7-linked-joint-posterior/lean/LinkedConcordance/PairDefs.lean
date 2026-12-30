module

public import LinkedConcordance.RateDefs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace LinkedConcordance


variable {n m p : ℕ}

def joined (s : State n m p) (l : Loci m) (i j : Samples n) : Prop :=
  ∃ b ∈ s.chromosomes, i ∈ b.descendants l ∧ j ∈ b.descendants l

instance (s : State n m p) (l : Loci m) (i j : Samples n) : Decidable (joined s l i j) :=
  inferInstanceAs (Decidable (∃ b ∈ s.chromosomes, i ∈ b.descendants l ∧ j ∈ b.descendants l))

def stationed (s : State n m p) (labels : Samples n → Fin p) : Prop :=
  ∀ b ∈ s.chromosomes, ∀ l i, i ∈ b.descendants l → b.population = labels i

def doubleMark {k : ℕ} (j j' : Fin k) (A : Finset (Samples n)) : Pattern n k :=
  shift (mutationMark j A) (mutationMark j' A)

end LinkedConcordance
